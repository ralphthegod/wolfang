import pyagrum as gum
import pyagrum.lib.image as gumimage
import matplotlib.pyplot as plt
import json
import os
from pathlib import Path
from typing import List, Dict, Generator
import math
import itertools
from itertools import combinations
from collections import defaultdict
import numpy as np
from math import prod
from itertools import product

########################################################################
# Utils
########################################################################

def print_cpts_posterior(idiag: gum.InfluenceDiagram, ie: gum.ShaferShenoyLIMIDInference, data: Dict) -> None:
  """
    Prints the Conditional Probability Tables (CPTs) and posteriors for each node in the influence diagram.
    Args:
        idiag (gum.InfluenceDiagram): The influence diagram object.
    Notes:
        - For nodes of type "chance" or "entropy", prints the CPT and posterior probability.
        - For nodes of type "utility", prints the utility table and posterior.
        - Assumes 'data' and 'ie' are available in the global scope.
    """
  for node in data['nodes']:
    if node["node_type"] in ["chance", "entropy"]:
        print(f"[CPT] Node {node['id']} CPT:")
        print(idiag.cpt(node['id']))
        print(ie.posterior(node['id']))
    elif node["node_type"] == "utility":
        print(f"[CPT] Node {node['id']} CPT:")
        print(idiag.utility(node['id']))
        print(ie.posterior(node['id']))

def _bn_from_id(idiag: gum.InfluenceDiagram) -> gum.BayesNet:
    """
    Constructs a BayesNet containing only the chance nodes from an InfluenceDiagram.
    Args:
        idiag (gum.InfluenceDiagram): The influence diagram to extract chance nodes from.
    Returns:
        gum.BayesNet: A Bayesian network with only the chance nodes and their arcs, 
                      with CPTs copied from the influence diagram.
    Notes:
        - Only nodes of type "chance" are included.
        - Only arcs between chance nodes are added.
        - CPTs are copied and normalized for each chance node.
        - If an exception occurs while copying a CPT, the node is skipped.
    """
    bn = gum.BayesNet("ID_chance_only")
    for n in idiag.names():
        if idiag.isChanceNode(n):
            bn.add(idiag.variable(n))
    for tail, head in idiag.arcs():
        tname = idiag.variable(tail).name()
        hname = idiag.variable(head).name()
        if tname in bn.names() and hname in bn.names():
            bn.addArc(tname, hname)
    for n in bn.names():
        if idiag.isChanceNode(n):
            try:
              cpt = idiag.cpt(n)
              bn.cpt(n).fillWith(cpt)
              bn.cpt(n).normalizeAsCPT()
            except: print(f"[BN] Exception on {n}, skipping.")
    return bn

########################################################################
# Influence Diagram Builder
########################################################################

def add_arc(idiag: gum.InfluenceDiagram, arc: Dict) -> None:
    _from = arc['from']
    _to = arc['to']

    print(f"[Arc] Creating arc from {_from} to {_to}.")

    idiag.addArc(_from, _to)


def add_node(idiag: gum.InfluenceDiagram, node: Dict) -> None:
    """
    Adds a node to the influence diagram based on its type and variable specification.
    Args:
        idiag (gum.InfluenceDiagram): The influence diagram to which the node will be added.
        node (Dict): A dictionary describing the node, with keys:
            - "id": Node identifier (str)
            - "node_type": Type of node ("chance", "entropy", "decision", "utility", "information")
            - "var_type": Variable type ("labelized", "numericaldiscrete"), optional (default: "labelized")
            - "values": List of possible values for the node
    Notes:
        - For "chance" and "entropy" nodes, adds a LabelizedVariable or NumericalDiscreteVariable.
        - For "decision" nodes, adds a LabelizedVariable.
        - For "utility" or "information" nodes, adds a utility node with the given id.
        - Prints debug information about the node being created.
        - Prints a warning if the node type is unsupported.
    """
    node_id = node["id"]
    node_type = node["node_type"]
    var_type = node.get("var_type", "labelized")
    values = node["values"]

    print(f"[Node] Creating node {node_id}, {node_type}, {var_type}, {values}.")

    if node_type in ["chance", "entropy"]:
        if var_type == "labelized":
            var = gum.LabelizedVariable(node_id, node_id, len(values))
            for i, v in enumerate(values):
                var.changeLabel(i, str(v))
            print(f"[Var] Labelized, values: {values}")

        elif var_type in ["numericaldiscrete"] :
            f_values = [float(i) for i in values]
            var = gum.NumericalDiscreteVariable(node_id, node_id, f_values)
            print("[Var] Numerical discrete, f_values: {f_values}")
        else:
            print("[Var] No var type found for {var_type}")
        idiag.addChanceNode(var)

    elif node_type == "decision":
        var = gum.LabelizedVariable(node_id, node_id, len(values))
        for i, v in enumerate(values):
            var.changeLabel(i, str(v))
        idiag.addDecisionNode(var)

    elif node_type == "utility" or node_type == "information":
        idiag.addUtilityNode(node_id)

    else:
        print(f"Unsupported node type '{node_type}' for node '{node_id}'")

def populate_utility(idiag: gum.InfluenceDiagram, node: Dict) -> None:
    """
    Populates the utility table for a utility node in the influence diagram.
    Args:
        idiag (gum.InfluenceDiagram): The influence diagram object.
        node (Dict): A dictionary describing the utility node, with keys:
            - "id": Node identifier (str)
            - "cpt": List of dictionaries, each with:
                - "row": Dict mapping parent variable names to their values
                - "probs": Utility value for the given parent configuration
    Notes:
        - For each row in the CPT, maps parent variable values to their indices.
        - Sets the utility value for the corresponding parent configuration.
    """
    u_id    = node["id"]
    raw_u   = node["cpt"]
    if not raw_u:
        return

    upot = idiag.utility(u_id)

    for row in raw_u:
        inst = {}
        for pname, pval in row["row"].items():
            pvar = idiag.variable(pname)
            inst[pname] = pvar.index(str(pval))
        upot[inst] = float(row["probs"])


def populate_cpt(idiag: gum.InfluenceDiagram, node: Dict) -> None:
    """
    Populates the Conditional Probability Table (CPT) for a node in the influence diagram.
    Args:
        idiag (gum.InfluenceDiagram): The influence diagram object.
        node (Dict): A dictionary describing the node, with keys:
            - "id": Node identifier (str)
            - "node_type": Type of node ("chance", "entropy", "decision", "utility", "information")
            - "evidence": Evidence value or "none"
            - "values": List of possible values for the node
            - "cpt": List of dictionaries describing the CPT. Each dictionary contains:
                - "row": Dict mapping parent variable names to their values
                - "probs": Dict mapping this node's values to probabilities
    Notes:
        - If the node is a utility node, delegates to populate_utility.
        - If the node is a decision or information node, skips CPT population.
        - If evidence is set, fills the CPT with a uniform distribution.
        - If the node is an entropy node, fills the CPT with a uniform distribution and skips population.
        - For root nodes (no parents), fills the CPT directly from the provided probabilities.
        - For other nodes, fills the CPT for each parent configuration and value.
        - Normalizes the CPT after population.
    """
    _id = node["id"]
    evidence = node["evidence"]

    if node["node_type"] == "utility":
        populate_utility(idiag, node)
        return

    if node["node_type"] == "information" or node["node_type"] == "decision":
        print(f"[CPT] Node {_id} is a decision or utility node, skipping CPT population.")
        return

    raw_cpt = node["cpt"]

    if evidence != "none":
        print(f"[CPT] Node {_id} is evidence, setting uniform distribution.")
        cpt = idiag.cpt(_id)
        e   = 1.0 / len(node["values"])
        try:
            cpt.fillWith([e] * cpt.shape[1] * 2)
        except IndexError:
            cpt.fillWith(e)
        cpt.normalizeAsCPT()
        return

    if node["node_type"] == "entropy":
        print(f"[CPT] Node {_id} is an entropy node, skipping CPT population.")
        cpt = idiag.cpt(_id)
        e = 1.0 / len(node["values"])
        cpt.fillWith(e)
        cpt.normalizeAsCPT()
        return

    print(f"[CPT] Populating node {_id}")

    cpt = idiag.cpt(_id)
    var_cur = idiag.variable(_id)

    if len(raw_cpt) == 1: # Root node
        root_probs = raw_cpt[0]["probs"]
        var = idiag.variable(_id)
        for label, prob in root_probs.items():
            index = var.index(label)
            cpt[index] = prob
        return

    for row in raw_cpt:
        parent_row = row["row"]
        probs      = row["probs"]

        parent_inst = {}
        for pname, pval in parent_row.items():
            pvar = idiag.variable(pname)
            parent_inst[pname] = pvar.index(str(pval))

        for own_label, prob in probs.items():
            inst = parent_inst.copy()
            inst[_id] = var_cur.index(str(own_label))
            cpt[inst] = prob

    cpt.normalizeAsCPT()

def generate_id(data: Dict) -> gum.InfluenceDiagram:
    idiag = gum.InfluenceDiagram()

    for node in data['nodes']:
        add_node(idiag, node)

    for arc in data['arcs']:
        add_arc(idiag, arc)

    for node in data['nodes']:
        populate_cpt(idiag, node)

    return idiag

#####################################################################
# Inference
#####################################################################

def make_inference(ie) -> None:
    ie.makeInference()


def get_evidence(idiag: gum.InfluenceDiagram, nodes: List) -> Dict:
    _evidence = {}

    for node in nodes:
        if node["evidence"] != "none":
            _evidence[node["id"]] = node["evidence"]

    return _evidence

def mutual_information(idiag: gum.BayesNet, ie: gum.LazyPropagation, x_id: str, y_id: str) -> float:
    """
    Computes the mutual information between two variables in a Bayesian network.
    Args:
        idiag (gum.BayesNet): The Bayesian network containing the variables.
        ie (gum.LazyPropagation): The inference engine for the network.
        x_id (str): The identifier of the first variable.
        y_id (str): The identifier of the second variable.
    Returns:
        float: The mutual information I(X;Y) in bits.
    Notes:
        - Uses the joint and marginal posteriors computed by the inference engine.
        - Sums over all value pairs (x, y) for the variables.
        - Skips terms where the joint probability is zero.
    """
    joint = ie.jointPosterior({x_id, y_id})
    px    = ie.posterior(x_id)
    py    = ie.posterior(y_id)

    dx = idiag.variable(x_id).domainSize()
    dy = idiag.variable(y_id).domainSize()

    mi = 0.0
    for ix in range(dx):
        for iy in range(dy):
            pxy = joint[{x_id: ix, y_id: iy}]
            if pxy == 0.0:
                continue
            mi += pxy * math.log2(pxy / (px[ix] * py[iy]))
    return mi


def _fill_information_utilities(idiag: gum.InfluenceDiagram, bn_idiag: gum.BayesNet, ie: gum.LazyPropagation, data: Dict, evidence: Dict) -> None:
    """
    Populates the utility tables for information nodes in the influence diagram.
    Args:
        idiag (gum.InfluenceDiagram): The influence diagram object.
        bn_idiag (gum.BayesNet): A Bayesian network version of the influence diagram.
        ie (gum.LazyPropagation): The inference engine for the network.
        data (Dict): The configuration data containing node definitions.
        evidence (Dict): Evidence values for nodes.
    Notes:
        - For each information node, finds the associated decision node and its labels.
        - Matches decision labels to entropy nodes based on naming conventions.
        - For each decision label, computes normalized entropy and average mutual information with other labels.
        - Sets the information utility (IU) as the harmonic mean of normalized entropy and average mutual information.
        - If no matching entropy node is found, raises an error.
        - Prints debug information for each step.
    """
    for node in data["nodes"]:
        if node["node_type"] != "information":
            continue

        info_id = node["id"]
        upot    = idiag.utility(info_id)

        parents = list(idiag.parents(info_id))
        if len(parents) != 1:
            raise ValueError(f"[InfoUtility] '{info_id}' should have only one parent decision node")
        dec_id  = parents[0]
        dec_var = idiag.variable(dec_id)
        dec_labels = [dec_var.label(i) for i in range(dec_var.domainSize())]

        print(f"[InfoUtility] Populating utility node '{info_id}' with decision node '{dec_id}' and labels {dec_labels}")

        label_to_base = {}
        for par in idiag.parents(dec_id):
            cid = idiag.variable(par).name()
            print(f"[InfoUtility] Checking parent node '{cid}' for information utility '{info_id}'")
            if not cid.endswith('_H'):
                continue
            core = cid[:-2]
            if '_' not in core:
                continue
            ent_label, var = core.split('_', 1)
            for dec_lab in dec_labels:
                base_dec_label = dec_lab.split('_', 1)[-1]
                if base_dec_label == ent_label:
                    print(f"[InfoUtility] Found matching label '{dec_lab}' for base '{core}' and entropy '{cid}'")
                    label_to_base[dec_lab] = (core, cid)
                    break

        if not label_to_base:
            raise RuntimeError(f"[InfoUtility] No entropy nodes found for decision node '{dec_id}' in information utility '{info_id}'")

        posteriors = {vid: ie.posterior(vid)
                      for vid in bn_idiag.names()
                      if idiag.isChanceNode(vid)}

        for lbl in dec_labels:
            if lbl not in label_to_base:
                upot[{dec_id: lbl}] = 0.0
                continue

            base_id, entropy_id = label_to_base[lbl]

            if entropy_id in evidence:
                print(f"[InfoUtility] Using evidence for entropy node '{entropy_id}'")
                H_norm = float(evidence[entropy_id])
            else:
                dist = posteriors[base_id]
                card = idiag.variable(base_id).domainSize()
                H_norm = dist.entropy() / math.log(card, 2)

            MI_vals = []
            for other_lbl in dec_labels:
                if other_lbl == lbl or other_lbl not in label_to_base:
                    continue
                other_base_id, _ = label_to_base[other_lbl]

                MI = mutual_information(bn_idiag, ie, base_id, other_base_id)
                card_other = idiag.variable(other_base_id).domainSize()
                MI_vals.append(MI / math.log(card_other, 2))

            MI_avg = sum(MI_vals)/len(MI_vals) if MI_vals else 0.0

            IU = 0.0
            if H_norm > 0 and MI_avg > 0:
                IU = 2.0 / (1.0/H_norm + 1.0/MI_avg)

            upot[{dec_id: lbl}] = IU
            print(f"[IU] {info_id} | {lbl:>10}  H={H_norm:.3f}  MI={MI_avg:.3f}  IU={IU:.3f}")



def setup_inference(idiag: gum.InfluenceDiagram, data: Dict) -> gum.ShaferShenoyLIMIDInference:
    """
    Sets up the inference engine for the influence diagram, including evidence and entropy node handling.

    Args:
        idiag (gum.InfluenceDiagram): The influence diagram object.
        data (Dict): The configuration data containing node definitions.

    Returns:
        gum.ShaferShenoyLIMIDInference: The inference engine set up with evidence and entropy node handling.
        Dict: The evidence dictionary used for inference.

    Notes:
        - Extracts evidence from the node definitions.
        - Initializes the inference engine and sets evidence.
        - Builds a support Bayesian network for entropy nodes to perform lightweight inference.
            - Removes unnecessary nodes from the support BN, keeping only those needed for entropy calculation.
            - Runs inference to obtain normalized entropy for entropy nodes and discretizes the value.
            - Adds discretized entropy as evidence for entropy nodes.
            - Populates information utilities after entropy evidence is set.
    """
    evidence = get_evidence(idiag, data['nodes'])

    ie = gum.ShaferShenoyLIMIDInference(idiag)

    if not evidence:
        print("[Inference setup] No evidence found, setting up inference without evidence.")
        ie.setEvidence({})
    else:
        evidence_str = {k: str(v) for k, v in evidence.items()}
        print(f"[Inference setup] Setting up inference with evidence: {evidence_str}")
        ie.setEvidence(evidence_str)

    # Create a support BN for entropy nodes lightweight inference
    # This is to avoid heavy inference on entropy nodes

    entropy_nodes = [node for node in data['nodes'] if node["node_type"] == "entropy"]

    support_idiag = _bn_from_id(idiag)

    # Remove unnecessary nodes from support BN (we need only nodes whos entropy should be
    # calculated).
    valid_nodes = set()
    for n in entropy_nodes:
        node_id = n["id"]
        parent_id = node_id.replace("_H", "")
        ancestors_id = support_idiag.ancestors(parent_id)
        valid_nodes.add(support_idiag.idFromName(parent_id))
        valid_nodes.update(ancestors_id)
    for n in support_idiag.nodes():
        if n not in valid_nodes:
            support_idiag.erase(n)

    support_ie = gum.LazyPropagation(support_idiag)

    for k,v in evidence.items():
      try:
          if k in support_idiag.names():
            support_ie.addEvidence(k, v)
      except gum.GumException as exc:
          break
    # Creating targets for the support inference engine
    # We add all chance nodes and joint targets for pairs of chance nodes
    chance_vars = [v for v in support_idiag.names()]
    for v in chance_vars:
        support_ie.addTarget(v)
    for i, v1 in enumerate(chance_vars):
        for v2 in chance_vars[i+1:]:
            support_ie.addJointTarget({v1, v2})

    if entropy_nodes:
        print(f"[Inference setup] Running inference to obtain entropy: {[node['id'] for node in entropy_nodes]}")
        make_inference(support_ie)
        for node in entropy_nodes:
            node_id = node["id"]
            parent_id = node_id.replace("_H", "")
            print(f"node_id: {node_id}, parent_id: {parent_id}")
            H = support_ie.posterior(parent_id).entropy()
            card = idiag.variable(parent_id).domainSize()
            H_max  = math.log(card, 2)
            H_norm = H / H_max
            value_labels = node["values"]
            idx = min(range(len(value_labels)), key=lambda i: abs(value_labels[i] - H_norm))
            discretized = str(value_labels[idx])
            print(f"[Inference setup] Node {node_id} has entropy: {H_norm}, index: {idx}, discretized value: {discretized}")
            ie.addEvidence(node_id, discretized)
            evidence[node_id] = discretized

    _fill_information_utilities(idiag, support_idiag, support_ie, data, evidence)

    print("[Inference setup] Inference setup complete.")
    return ie, evidence

from typing import Tuple

def get_best_utility(idiag: gum.InfluenceDiagram, ie: gum.ShaferShenoyLIMIDInference, data: Dict, evidence: Dict) -> Tuple[object, str]:
    """
    Finds the action (decision) that maximizes the total expected utility in the influence diagram.
    Args:
        idiag (gum.InfluenceDiagram): The influence diagram object.
        ie (gum.ShaferShenoyLIMIDInference): The inference engine for the diagram.
        evidence (Dict): The current evidence dictionary.
    Returns:
        object: The evidence dictionary corresponding to the action with the highest total utility.
    Notes:
        - Iterates over all possible actions for the first decision node.
        - For each action, sets the evidence and runs inference.
        - Computes the weighted sum of expected utilities for all utility nodes.
        - Returns the evidence dictionary for the action with the highest total utility.
        - Prints debug information for each action and utility node.
    """
    util_nodes = [n for n in data['nodes'] if n['node_type']=='utility' or n['node_type']=='information']
    if len(util_nodes) < 1:
        raise Exception("[Maximize total utility] [Error] No utility nodes found.")
    decision_nodes = [n for n in data['nodes'] if n['node_type']=='decision']
    decision_node = decision_nodes[0]['id']
    actions = idiag.variable(decision_node).labels()
    print(f"[Maximize total utility] Actions: {actions}")
    best_action = None
    best_value = float("-inf")

    for action in actions:
        ie = gum.ShaferShenoyLIMIDInference(idiag)
        evidence_n = evidence.copy()
        evidence_n[decision_node] = action

        evidence_n = {k: str(v) for k, v in evidence_n.items()}
        ie.setEvidence(evidence_n)

        print(f"[Maximize total utility] Make inference with Action {action}")

        ie.makeInference()

        total = 0.0
        for node in util_nodes:
            weight = float(node.get("weight", 1.0))
            meanVar = ie.meanVar(node['id'])
            u = meanVar["mean"]
            print(f"[Maximize total utility] Node {node['id']} mean: {u:.3f}")
            total += weight * u

        print(f"[Maximize total utility] Action: {action}, Total Utility: {total:.3f}")
        if total > best_value:
            best_value = total
            best_action = action
            best_evidence = evidence_n

    print(f"[Maximize total utility] Best action: {best_action} with utility {best_value}")
    return best_evidence, best_action

def _load_graph_nodes(path: str = "graph_nodes.txt") -> set[str]:
    file_path = Path(path)
    if not file_path.exists():
        return set()
    return {
        line.strip()
        for line in file_path.read_text(encoding="utf-8-sig").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    }


def _filter_graph(dot, selected_nodes: set[str]):
    def node_name(value: str) -> str:
        return value.strip('"')

    graph_nodes = {
        node_name(node.get_name())
        for node in dot.get_nodes()
        if node_name(node.get_name()) != "node"
    }
    unknown_nodes = selected_nodes - graph_nodes
    if unknown_nodes:
        raise ValueError(f"Unknown graph nodes: {sorted(unknown_nodes)}")

    for edge in dot.get_edges():
        if (
            node_name(edge.get_source()) not in selected_nodes
            or node_name(edge.get_destination()) not in selected_nodes
        ):
            dot.del_edge(edge.get_source(), edge.get_destination())

    for node in dot.get_nodes():
        name = node_name(node.get_name())
        if name != "node" and name not in selected_nodes:
            dot.del_node(node.get_name())

    return dot


def export_inference_graph(idiag, ie, evidence, output_path: Path) -> None:
    selected_nodes = _load_graph_nodes()
    if not selected_nodes:
        gumimage.exportInference(
            model=idiag,
            filename=str(output_path),
            engine=ie,
            evs=evidence,
            size="40",
        )
        return

    import cairosvg

    dot = gumimage.prepareShowInference(
        model=idiag,
        engine=ie,
        evs=evidence,
        targets=selected_nodes,
        size="40",
    )
    dot = _filter_graph(dot, selected_nodes)
    svg = gumimage.dot_as_svg_string(dot, size="40")
    cairosvg.svg2png(bytestring=svg.encode("utf-8"), write_to=str(output_path))

#####################################################################
# Main
#####################################################################

def run(data: dict) -> str:

    idiag = generate_id(data)
    #gnb.showInfluenceDiagram(idiag, size=40)

    ie, evidence = setup_inference(idiag, data)
    #make_inference(ie, idiag)

    #gnb.showInference(idiag, evs=evidence, engine=ie, size=70)

    evidence_with_optimal_action, optimal_action = get_best_utility(idiag,ie,data,evidence)

    #gnb.showInference(idiag, evs=evidence_with_optimal_action, engine=ie, size=100)

    graphviz_bin = Path(os.environ.get("ProgramFiles", r"C:\Program Files")) / "Graphviz" / "bin"
    if (graphviz_bin / "dot.exe").exists() and str(graphviz_bin) not in os.environ.get("PATH", ""):
        os.environ["PATH"] = f"{graphviz_bin}{os.pathsep}{os.environ.get('PATH', '')}"

    output_dir = Path("images")
    output_dir.mkdir(exist_ok=True)
    export_inference_graph(idiag, ie, evidence_with_optimal_action, output_dir / "inference.png")

    #print_cpts_posterior(idiag)
    
    return optimal_action
