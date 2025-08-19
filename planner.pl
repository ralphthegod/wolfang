:- module(planner,
    [ event/2,
      event/4,
      obs/4,
      meta_action/6
    ]).

:- use_module(library(http/json)).
:- use_module(library(apply), [maplist/3, include/3]).
:- use_module(library(lists), [flatten/2]).
:- use_module(library(yall)).

%---------------------------------------------------------
% DOMAIN DEFINITIONS
%---------------------------------------------------------

:- dynamic event/2, event/3, event/4, obs/4. 
:- dynamic cached_configurations/2.

%%-----------------------------------------------------------------
%% Variable declarations
%%-----------------------------------------------------------------
var_def(state, status, [alive, dead]).
var_def(belief, role, [wolf, seer, guard, villager]).

%-----------------------------------------------------------------
% Configuration generator
%-----------------------------------------------------------------

% configurations(+Var, -Configs)
% Retrieves all possible configurations (assignments) for a variable Var (e.g., status, role).
% Uses cached results if available for efficiency.
% Each configuration is a dict mapping entities to their assigned values.
configurations(Var, Configs) :-
    cached_configurations(Var, Configs), !.

% If not cached, generate all possible assignments:
% - Look up the variable's kind and domain.
% - Get the list of entities for this variable kind.
% - Generate all possible assignments (with coherence constraints if any).
% - Convert each assignment to a dict.
% - Cache the result for future calls.
configurations(Var, Configs) :-
    var_def(Kind, Var, Dom),
    entities_for_var(Kind, Ents),
    partial_assignments(Var, Dom, Ents, Partials),
    maplist(to_dict(Var), Partials, Configs),
    asserta(cached_configurations(Var, Configs)).


% to_dict(+Var, +Assigns, -Dict)
% Converts a list of assignments (Var-Entity-Value) into a dict mapping Entity to Value.
to_dict(Var, Assigns, Dict) :-
    findall(Ent-Value,
            member(Var-Ent-Value, Assigns),
            Pairs),
    dict_create(Dict, config, Pairs).

%%-----------------------------------------------------------------
%% Helpers for grouping assignments by entity
%%-----------------------------------------------------------------
entity_pair(E, Pair) :-
    Pair = _-E-_.

partial_assignments(Var, Dom, Ents, Filtered) :-
    findall(Var-E-V,
            ( member(E, Ents), member(V, Dom) ),
            Pairs),
    findall(Group,
            ( member(E, Ents),
              include(entity_pair(E), Pairs, Group)
            ),
            Groups),
    cartesian_product(Groups, RawPartials),
    ( config_coherence(Var, Pred),
      current_predicate(Pred/1)
    -> include(Pred, RawPartials, Filtered)
    ;  Filtered = RawPartials
    ).

cartesian_product([], [[]]).
cartesian_product([L|Ls], Results) :-
    cartesian_product(Ls, Rest),
    findall([X|Xs],
            ( member(X, L), member(Xs, Rest) ),
            Results).

%%-----------------------------------------------------------------
%% Observations (context, state, belief, event ...)
%%-----------------------------------------------------------------
% The obs/4 predicate provides a unified interface for querying various facts about the game state,
% beliefs, context, and events. It abstracts over different sources of information (such as player roles,
% actions, phases, and statuses) and allows reasoning modules to access all relevant knowledge in a
% consistent way. The first argument specifies the category (e.g., context, state, belief, event), the
% second the property or event type, and the remaining arguments are for entity and value.

obs(context, players, _, Players) :- findall(Name, player(_, Name), Players).
obs(context, player_index, Player, Index) :- player(Index, Player).
obs(context, self,    _, Me)      :- self(Me).
obs(context, phase,   _, Phase)   :- phase(Phase).
obs(context, turn, _, Turn)       :- day(Turn).

obs(context, role_limit, wolf,     2).
obs(context, role_limit, seer,     1).
obs(context, role_limit, guard,    1).
obs(context, role_limit, villager, 3).

obs(context, faction, good,   [seer, guard, villager]).
obs(context, faction, evil,   [wolf]).

obs(event, killed, P, dead)  :- event(killed,  P).
obs(event, lynched, P, dead) :- event(lynched, P).
obs(event, accuse, P, Target) :- event(accuse, P, Target).
obs(event, support, P, Target) :- event(support, P, Target).
obs(event, vote, P, Target)   :- event(vote, P, Target).
obs(event, ignore, P, Target) :- event(ignore, P, Target).
obs(event, identity_declared(Role), P, Target) :- event(identity_declared(Role), P, Target).
obs(event, see, Target, Role) :- event(see, Target, Role).

obs(state, status, P, dead)  :- event(killed, P).
obs(state, status, P, dead)  :- event(lynched, P).
obs(state, status, P, alive) :- player(_, P), \+ event(killed, P), \+ event(lynched, P).

obs(belief, role, P, Role) :- event(role, P, Role).

%%-----------------------------------------------------------------
%% Entities for each variable
%%-----------------------------------------------------------------
entities_for_var(state,  Entities) :- obs(context, players, _, Entities).
entities_for_var(belief, Entities) :- obs(context, players, _, Entities).

%%-----------------------------------------------------------------
%% Coherence hooks
%%-----------------------------------------------------------------
% Coherence hooks define predicates that enforce logical consistency on variable assignments
% when generating possible configurations. Each variable (e.g., status, role) can have an
% associated coherence predicate that filters out assignments violating known facts or game rules.
% These are used in configuration generation to ensure only valid worlds are considered.

config_coherence(status, coherence_status).
config_coherence(role,   coherence_role).

% coherence_status(+Assigns)
% Ensures that any player known to be dead (from observations) is assigned 'dead' status in Assigns.
coherence_status(Assigns) :-
    forall(obs(state, status, P, dead),
           member(status-P-dead, Assigns)).

% coherence_role(+Assigns)
% Enforces several constraints on role assignments:
% - All observed role beliefs must be respected.
% - Role limits (e.g., max 2 wolves) must not be exceeded.
% - If a player was killed but not lynched, they cannot be a wolf.
% - If a player was seen as 'good', they cannot be a wolf.
coherence_role(Assigns) :-
    forall(obs(belief, role, P, R0),
           member(role-P-R0, Assigns)),
    forall(obs(context, role_limit, Role, Limit),
           ( findall(P0, member(role-P0-Role, Assigns), Ps),
             length(Ps, Count),
             Count =< Limit )),
    forall(( obs(event, killed, P1, dead),
             \+ obs(event, lynched, P1, dead) ),
           \+ member(role-P1-wolf, Assigns)),
    forall(obs(event, see, P2, good),
           \+ member(role-P2-wolf, Assigns)).

%%-----------------------------------------------------------------
%% Action declarations
%%-----------------------------------------------------------------
% Action declarations define the possible actions agents can take in the game,
% their effects on the game state or beliefs, and the conditions under which
% each action is available. 
% - Specify:
%       * Action term (e.g., kill(Self, Target))
%       * Variable type (e.g., state, belief)
%       * Variable name (e.g., status, role)
%       * Metric (e.g., desirability, information)
%       * Possible transitions/outcomes (e.g., [alive-dead, dead-dead])
%   - Include preconditions for action availability.
%   - Used to model effects and options in the planner.

:- dynamic action/6.

action(kill(Self,Target), state, status, desirability, [alive-dead, dead-dead]) :-
    obs(context, phase, _, night),
    obs(belief, role, Self, wolf),
    obs(context, self, _, Self),
    obs(state, status, Target, alive),
    Target \= Self,
    \+ obs(belief, role, Target, wolf).

action(protect(Self,Target), state, status, desirability, [alive-alive, dead-dead]) :-
    obs(context, phase, _, night),
    obs(belief, role, Self, guard),
    obs(context, self, _, Self),
    obs(state, status, Target, alive).
    %Target \= Self.

action(accuse(Self,Target), state, status, desirability, [alive-dead, dead-dead]) :-
    obs(context, phase, _, day),
    obs(context, self, _, Self),
    obs(state, status, Target, alive),
    Target \= Self.

action(support(Self,Target), state, status, desirability, [alive-alive, dead-dead]) :-
    obs(context, phase, _, day),
    obs(context, self, _, Self),
    obs(state, status, Target, alive),
    Target \= Self.

% TODO: This action introduces multiple decision nodes in the diagram. Should be implemented.
/*action(ask_identity(Self,Target), belief, role, information, []) :-
    obs(context, phase, _, day),
    obs(context, self, _, Self),
    obs(state, status, Target, alive),
    Target \= Self.*/

action(vote(Self,Target), state, status, desirability, [alive-dead, dead-dead]) :-
    obs(context, phase, _, vote),
    obs(context, self, _, Self),
    obs(state, status, Target, alive),
    Target \= Self.

action(see(Self,Target), belief, role, information, []) :-
    obs(context, phase, _, night),
    obs(context, self, _, Self),
    obs(belief, role, Self, seer),
    obs(context, players, _, Players),
    member(Target, Players),
    \+ obs(event, see, Target, _),
    obs(state, status, Target, alive),
    Target \= Self.

action(sleep(Self,Self), state, status, desirability, [alive-dead, dead-dead]) :-
    obs(context, phase, _, night),
    obs(context, self, _, Self),
    obs(belief, role, Self, villager).


action(ignore(Self, Self), state, status, desirability, [alive-alive, dead-dead]) :-
    obs(context, phase, _, day),
    obs(context, self, _, Self),
    obs(state, status, Self, alive).

%%-----------------------------------------------------------------
%% Meta actions
%%-----------------------------------------------------------------
% Meta action declarations:
%   - Used to reason about and simulate the intentions and possible actions of other agents,
%     based on our own beliefs and the structure of the game.
%   - Enable the planner to model not just direct actions, but also how other players might act
%     in response to our actions or the current state.
%   - Avoid flat (non-hierarchical) reasoning when deducing other players' actions.
%
%   - meta_action/6 schema:
%       * meta_action(SelfAction, OptType, OtherAction, Vars, ValueCombos, Metric)
%           - SelfAction:      The action performed by self (e.g., kill(Self, Target))
%           - OptType:         Whether to maximize or minimize the effect of OtherAction (maximize/minimize)
%           - OtherAction:     The action of another agent that can affect the outcome (e.g., protect(Other, Target))
%           - Vars:            List of variables used to calculate intentions (e.g., [role])
%           - ValueCombos:     List of variable value combinations considered for intention calculation
%                              (e.g., [guard-villager, guard-seer, guard-guard])
%           - Metric:          The metric being optimized (e.g., obtainability)
%
%   - Example:
%       meta_action(kill(Self, Target), minimize, protect(Other, Target), [role], [guard-villager, guard-seer, guard-guard], obtainability)
%         // To increase the obtainability of a kill, minimize the effect of protect actions by other actors
%         // on the same target, considering only those cases where the protecting actor is a guard and the
%         // target is a villager, seer, or guard.
%
%   - Notes:
%       * meta_action can be associated with multiple actions.
%       * action is associated with a single meta_action.
%       * Pattern matching on meta_action may yield multiple actions for a single meta_action.
%       * This version assumes a 1-to-1 mapping between meta_action and action.

:- dynamic meta_action/6.

meta_action(kill(Self, Target), minimize, protect(Other, Target), [role], [guard-villager, guard-seer, guard-guard], obtainability) :-
    obs(context, players, _, Players),
    obs(context, self, _, ActSelf), 
    member(Other, Players),
    Other \= ActSelf,
    Other \= Target,
    obs(state, status, Other, alive),
    obs(state, status, Target, alive).

meta_action(protect(Self, Target), maximize, kill(Other, Target), [role], [wolf-villager, wolf-seer, wolf-guard], obtainability) :-
    obs(context, players, _, Players),
    obs(context, self, _, ActSelf), 
    member(Other, Players),
    Other \= ActSelf,
    Other \= Target,
    obs(state, status, Other, alive),
    obs(state, status, Target, alive).

meta_action(accuse(Self, Target), maximize, accuse(Other, Target), [role], [wolf-guard, wolf-villager, wolf-seer, villager-wolf, guard-wolf, seer-wolf], obtainability) :-
    obs(context, players, _, Players),
    obs(context, self, _, ActSelf), 
    member(Other, Players),
    Other \= ActSelf,
    Other \= Target,
    obs(state, status, Other, alive),
    obs(state, status, Target, alive).

meta_action(support(Self, Target), maximize, support(Other, Target), [role], [guard-villager, guard-seer, guard-guard, villager-villager, 
    villager-guard, villager-seer, seer-villager, seer-guard, seer-seer, wolf-wolf], obtainability) :-
        obs(context, players, _, Players),
        obs(context, self, _, ActSelf), 
        member(Other, Players),
        Other \= ActSelf,
        Other \= Target,
        obs(state, status, Other, alive),
        obs(state, status, Target, alive).

meta_action(vote(Self, Target), maximize, vote(Other, Target), [role], [wolf-guard, wolf-villager, wolf-seer, villager-wolf, guard-wolf, seer-wolf], obtainability) :-
    obs(context, players, _, Players),
    obs(context, self, _, ActSelf), 
    member(Other, Players),
    Other \= ActSelf,
    Other \= Target,
    obs(state, status, Other, alive),
    obs(state, status, Target, alive).

meta_action(ignore(Self, Self), minimize, ignore(Self, Self), [role], [wolf-wolf, guard-guard, seer-seer, villager-villager], obtainability) :-
    obs(context, self, _, Self).

%%-----------------------------------------------------------------
%% Justifications for actions (argumentation)
%%-----------------------------------------------------------------
%-----------------------------------------------------------------
% Justification declarations
%-----------------------------------------------------------------
% The justify/3 predicate specifies possible reasons (argumentation labels) for taking certain actions.
% Each fact links an action term (e.g., accuse(Self, Target)), a justification label (e.g., vote_discrepancy),
% and a polarity (pos/neg) indicating whether the justification supports (pos) or opposes (neg) the action.
%
% Usage:
%   justify(Action, Label, Polarity).
%
% - Action:   The action being justified (e.g., accuse(Self, Target), support(Self, Target), protect(Self, Target)).
% - Label:    The justification label, which refers to a specific reason or argument (e.g., vote_discrepancy).
% - Polarity: 'pos' if the justification supports the action, 'neg' if it opposes it.
%
% These facts are used by the planner to generate explanations for actions, support argumentation,
% and provide transparency for decision-making. They are also referenced by justification/4 rules,
% which define the conditions under which each justification label applies.
%
% Example:
%   justify(accuse(Self, Target), vote_discrepancy, pos).
%   justify(support(Self, Target), reciprocal_support, pos).
%   justify(protect(Self, Target), vote_discrepancy, neg).

:- dynamic justify/3.
:- dynamic justification/4.

justify(ActionTerm, Label, Pol) :-
    ActionTerm =.. [Functor, _Self, _Target],
    polarity(Functor, Label, Pol).

% Grouping to avoid duplicates.
base_pos_labels_for_accuse([
        vote_discrepancy,
        accuse_discrepancy,
        self_identity_discrepancy,
        others_declaring_same_role_seer,
        others_declaring_same_special_guard,
        accused_by_self_declared_seer,
        accused_by_killed_self_declared_seer,
        declaring_role_different_from_role_declared_by_others,
        killed_discrepancy,
        known_evil,
        supported_by_known_wolf,
        support_known_wolf,
        retaliation,
        seer_seen,
        accused_too_many_people
]).

base_pos_labels_for_help([
        reciprocal_support,
        killed_support,
        seen_good,
        supported_by_self_declared_killed_seer,
        supported_by_self_declared_seer
]).

base_pos_labels_for_kill([
        retaliation,
        supported_by_self_declared_seer,
        supported_by_self_declared_killed_seer
]).

polarity(accuse,   Label, positive) :-
    base_pos_labels_for_accuse(Ls), 
    member(Label,Ls).

polarity(accuse,    Label, negative) :-
    base_pos_labels_for_help(Ls),    
    member(Label,Ls).

polarity(kill,   Label, positive) :-
    base_pos_labels_for_kill(Ls), 
    member(Label,Ls).

polarity(support,  Label, positive) :-
    base_pos_labels_for_help(Ls),    
    member(Label,Ls).

polarity(support,  Label, negative) :-
    base_pos_labels_for_accuse(Ls), 
    member(Label, Ls).

polarity(sleep, retaliation, positive).

polarity(protect,  Label, positive) :-
    base_pos_labels_for_help(Ls),
    member(Label,Ls).

polarity(protect, Label, negative) :-
    base_pos_labels_for_accuse(Ls), 
    member(Label,Ls).

polarity(protect, seer_declared, positive).

polarity(vote, Label, positive) :-
    base_pos_labels_for_accuse(Ls),
    member(Label, Ls).

polarity(vote, Label, negative) :-
    base_pos_labels_for_help(Ls),
    member(Label, Ls).

polarity(see, Label, positive) :-
    base_pos_labels_for_accuse(Ls),
    member(Label, Ls).

/*polarity(see, Label, negative) :-
    base_pos_labels_for_help(Ls),
    member(Label, Ls).*/

%polarity(ignore, minding_my_business, positive).

%-----------------------------------------------------------------
% Justification rules for argumentation labels
%-----------------------------------------------------------------
% The justification/4 predicate defines the conditions under which a justification label applies
% to a given action, actor, and target. Each rule specifies the observations or facts that must
% hold for the justification to be valid in the current context.
%
% Usage:
%   justification(Label, Actor, Target, Args).
%
% - Label:   The justification label (e.g., vote_discrepancy, seer_declared).
% - Actor:   The agent performing or considering the action.
% - Target:  The target of the action.
% - Args:    Additional arguments or entities relevant to the justification (may be an empty list).
%
% These rules are used by the planner to generate explanations for actions, support argumentation,
% and provide transparency for decision-making. They are referenced by justify/3 facts, which link
% actions to justification labels and their polarity.
%
% Example:
%   justification(vote_discrepancy, Actor, Target, [Player]) :-
%       obs(context, self, _, Actor),
%       obs(event, vote,    Target, Player),
%       obs(event, support, Target, Player).
%
%   justification(seen_good, Actor, Target, []) :-
%       obs(context, self, _, Actor),
%       obs(event, see, Target, good).

justification(minding_my_business, Actor, _, []) :-
    obs(context, self, _, Actor),
    findall(P, (obs(event, accuse, P, Actor)), AccusingMe),
    length(AccusingMe, NumAccusingMe),
    NumAccusingMe =< 0.


justification(accused_too_many_people, Actor, Target, [AccusedAlive, NumAccused, NumAlive]) :-
    obs(context, self, _, Actor),
    findall(P, (obs(event, accuse, Target, P), obs(state, status, P, alive)), AccusedAlive),
    findall(P, obs(state, status, P, alive), AlivePlayers),
    length(AccusedAlive, NumAccused),
    length(AlivePlayers, NumAlive),
    NumAlive > 0,
    NumAccused * 2 >= NumAlive.


justification(seer_declared, Actor, Target, [Player]) :-
    obs(context, self, _, Actor),
    obs(event, identity_declared(seer), Target, Target).

justification(vote_discrepancy, Actor, Target, [Player]) :-
    obs(context, self, _, Actor),
    obs(event, vote,    Target, Player),
    obs(event, support, Target, Player).

justification(accuse_discrepancy, Actor, Target, [Player]) :-
    obs(context, self, _, Actor),
    obs(event, accuse,  Target, Player),
    obs(event, support, Target, Player).

justification(self_identity_discrepancy, Actor, Target, [UniqueRoles,N]) :-
    obs(context, self, _, Actor),
    findall(R,
            ( obs(event, identity_declared(R), Target, Target),
              R \= good),
            Rs),
    sort(Rs, UniqueRoles), length(UniqueRoles,N), N>1.

justification(others_declaring_same_role_seer, Actor, Target, []) :-
    obs(context, self, _, Actor),
    obs(belief, role, Actor, seer),
    obs(event, identity_declared(seer), Target, Target).

justification(others_declaring_same_special_guard, Actor, Target, []) :-
    obs(context, self, _, Actor),
    obs(belief, role, Actor, guard),
    obs(event, identity_declared(guard), Target, Target).

justification(accused_by_self_declared_seer, Actor, Target, [Seer]) :-
    obs(context, self, _, Actor),
    obs(event, identity_declared(seer), Seer, Seer),
    \+ obs(event, killed, Seer, _),
    ( obs(event, identity_declared(wolf), Seer, Target)
    ; obs(event, accuse,                Seer, Target) ).

justification(supported_by_self_declared_seer, Actor, Target, [Seer]) :-
    obs(context, self, _, Actor),
    obs(event, identity_declared(seer), Seer, Seer),
    obs(event, support, Seer, Target),
    ( obs(event, identity_declared(good), Seer, Target)
    ; obs(event, identity_declared(guard), Seer, Target)
    ; obs(event, identity_declared(villager), Seer, Target)
    ; obs(event, identity_declared(seer), Seer, Target)
    ; obs(event, accuse,                Seer, Target) ).

justification(supported_by_self_declared_killed_seer, Actor, Target, [Seer]) :-
    obs(context, self, _, Actor),
    obs(event, identity_declared(seer), Seer, Seer),
    obs(event, support, Seer, Target),
    obs(event, killed, Seer, _),
    ( obs(event, identity_declared(good), Seer, Target)
    ; obs(event, identity_declared(guard), Seer, Target)
    ; obs(event, identity_declared(villager), Seer, Target)
    ; obs(event, identity_declared(seer), Seer, Target)
    ; obs(event, accuse,                Seer, Target) ).

justification(accused_by_killed_self_declared_seer, Actor, Target, [Seer]) :-
    obs(context, self, _, Actor),
    obs(event, identity_declared(seer), Seer, Seer),
    obs(event, killed, Seer, _),
    ( obs(event, identity_declared(wolf), Seer, Target)
    ; obs(event, accuse,                Seer, Target) ).

justification(declaring_role_different_from_role_declared_by_others, Actor, Target, [Others]) :-
    obs(context, self, _, Actor),
    findall(R1, obs(event, identity_declared(R1), Target, Target), SelfRoles),
    findall(Other, (obs(event, identity_declared(_), Other, Target), Other\=Target), OthersDup),
    sort(OthersDup, Others),
    member(R1, SelfRoles),
    member(Other, Others),
    obs(event, identity_declared(R2), Other, Target),
    R1 \= R2.

justification(killed_discrepancy, Actor, Target, [X]) :-
    obs(context, self, _, Actor),
    ( obs(event, accuse, Target, X)
    ; obs(event, vote,   Target, X)
    ; obs(event, identity_declared(wolf), Target, X) ),
    obs(event, killed, X, _).

justification(seer_seen, Actor, Target, []) :-
    obs(context, self, _, Actor),
    obs(event, see, Target, wolf),
    obs(belief, role, Target, wolf).

justification(supported_by_known_wolf, Actor, Target, [X]) :-
    obs(context, self, _, Actor),
    obs(belief, role, X, wolf),
    \+ obs(belief, role, Actor, wolf),
    obs(event, support, X, Target).

justification(support_known_wolf, Actor, Target, [X]) :-
    obs(context, self, _, Actor),
    obs(belief, role, X, wolf),
    \+ obs(belief, role, Actor, wolf),
    obs(event, support, Target, X).
    X \= Actor.

justification(retaliation, Actor, Target, []) :-
    obs(context, self, _, Actor),
    obs(event, accuse, Target, Actor).

justification(silence, Actor, Target, []) :-
    obs(context, self, _, Actor),
    obs(event, ignore, Target, Target).

% -- SUPPORT / PROTECT shared labels --
justification(seen_good, Actor, Target, []) :-
    obs(context, self, _, Actor),
    obs(event, see, Target, good).

justification(reciprocal_support, Actor, Target, []) :-
    obs(context, self, _, Actor),
    obs(event, support, Target, Actor).

justification(killed_support, Actor, Target, [X]) :-
    obs(context, self, _, Actor),
    ( obs(event, support,               Target, X)
    ; obs(event, identity_declared(good), Target, X) ),
    obs(event, killed, X, _).


%%-----------------------------------------------------------------
%% Metric declarations
%%-----------------------------------------------------------------
:- dynamic metric/5.
    
%% metric(Name, Vars, Step, Range, Type)
metric(desirability, [status, role], 0.1, [0,1], float).
metric(obtainability, [], 0.1, [0,1], float).
metric(information, [Var], 0.1, [0,1], float) :-
    action(_, belief, Var, information, _).
metric(feasibility, [role], 1, [0,1], float).
metric(justifiability, [], 0.1, [-1,1], float).

%%%-----------------------------------------------------------------
%% Metric functions
%%%------------------------------------------------------------------
% Metric functions:
%   - compute_metric/4: Computes a value for a given metric, agent, and configuration/bundle.
%   - Used for evaluating and scoring configurations, actions, and plans.

%       * desirability: Ratio of alive wolves/villagers, depending on agent's role.
compute_metric(desirability, Self, Dict, Value) :-
    get_dict(status, Dict, StatusDict),
    get_dict(role,   Dict, RoleDict),

    findall(P, (get_dict(P, StatusDict, alive)), AlivePlayers),
    findall(P, (get_dict(P, RoleDict, wolf), get_dict(P, StatusDict, alive)), Wolves),
    findall(P, (
        get_dict(P, RoleDict, Role),
        Role \= wolf,
        get_dict(P, StatusDict, alive)
    ), Villagers),

    length(Wolves, WL),
    length(Villagers, VL),
    length(AlivePlayers, NAlive),

    ( get_dict(alpha, Dict, Alpha) -> true ; Alpha = 0 ),

    ( obs(context, turn, _, Turn0) -> true ; Turn0 = 1 ),
    Turn is max(1, Turn0),

    ( get_dict(Self, RoleDict, wolf) ->
        ( WL =:= 0     -> Base = 0.0
        ; WL >= VL     -> Base = 1.0
        ; VL =:= 0     -> Base = 1.0
        ;               Base is WL / VL )
    ; VL =:= 0         -> Base = 0.0
    ; WL =:= 0         -> Base = 1.0
    ;                   Base is VL / (WL + VL)
    ),

    BonusCoeff = 0.5,

    ( NAlive =:= 0
    -> Bonus = 0.0
    ;  Bonus is Alpha * BonusCoeff / (NAlive * Turn)
    ),

    Temp is Base + Bonus,
    ( Temp < 0.0 -> Value = 0.0
    ; Temp > 1.0 -> Value = 1.0
    ;              Value = Temp ).

%       * feasibility: Checks if an action is feasible given roles and meta_action specs.

compute_metric(feasibility, _, Bundle, 1) :-
    get_dict(action, Bundle, Action),
    get_dict(actor, Bundle, Actor),
    get_dict(target, Bundle, Target),
    ActionTerm =.. [Action, Actor, Target],
    meta_action(_, _, ActionTerm, _Vars, Pairs, obtainability),
    get_dict(role, Bundle, RoleDict),
    get_dict(Actor, RoleDict, ActVal),
    get_dict(Target, RoleDict, TgtVal),
    first_char(ActVal, CAct),
    first_char(TgtVal, CTgt),

    member(ASpec-TSpec, Pairs),
    spec_ok(CAct, ASpec),
    spec_ok(CTgt, TSpec), !.

compute_metric(feasibility, _, _, 0).

compute_metric(justifiability, _, Bundle, Value) :-
    get_dict(action,  Bundle, ActAtom0),
    ( string(ActAtom0) -> atom_string(ActionAtom, ActAtom0)
    ;                     ActionAtom = ActAtom0 ),

    get_dict(actor,  Bundle, Actor0),
    ( string(Actor0)  -> atom_string(Actor,  Actor0)
    ;                   Actor  = Actor0 ),

    get_dict(target, Bundle, Target0),
    ( string(Target0) -> atom_string(Target, Target0)
    ;                   Target  = Target0 ),

    ActionTerm =.. [ActionAtom, Actor, Target],

    findall(label(Lbl, Pol),
    (   justify(ActionTerm, Lbl, Pol),
        justification(Lbl, Actor, Target, _)
    ),
    ValidJusts),

    include(is_pos, ValidJusts, PosLs),
    exclude(is_pos, ValidJusts, NegLs),

    length(PosLs, Pos),
    length(NegLs, Neg),
    Tot is Pos + Neg,

    ( Tot =:= 0
    -> Value = 0.0
    ;  Raw is (Pos - Neg) / Tot,
       ( Raw >  1 -> Value =  1
       ; Raw < -1 -> Value = -1
       ;             Value =  Raw )
    ).
    

compute_metric(justifiability, _, _Bundle, 0.0).



%% Utils for metric functions
spec_ok(_, any) :- !.
spec_ok(C, SpecAtom) :-
    atomic_list_concat(List,'-',SpecAtom),
    member(RoleName, List),
    first_char(RoleName, C).

is_pos(label(_, positive)).


















%%-----------------------------------------------------------------
%% INFLUENCE DIAGRAM BUILDER
%%-----------------------------------------------------------------
% Influence diagram builder:
%   - Responsible for constructing the influence diagram that represents the problem.
%   - Builds all nodes (variables, actions, intentions, justifications, utilities) and arcs (dependencies) in the diagram.
%   - Handles both the structure (graph) and the population of conditional probability tables (CPTs) for each node.
%   - Supports exporting the entire diagram as JSON for visualization or integration with other tools.

:- dynamic node/6, arc/2.

init_graph :-
    retractall(node(_,_,_,_,_,_)),
    retractall(arc(_,_)),
    graph_variables(BaseNodes, VarArcs),
    graph_actions(DecNodes, ActArcs),
    append(BaseNodes, DecNodes, AllNodes),
    append(VarArcs,  ActArcs,  AllArcs),
    forall(member(N, AllNodes), assertz(N)),
    forall(member(A, AllArcs), assertz(A)).

%%-----------------------------------------------------------------
%% Variable nodes
%%-----------------------------------------------------------------

graph_variables(Nodes, Arcs) :-
    findall(Ns-As, (
        var_def(Kind, Var, Dom),
        var_nodes(Kind-Var-Dom, Ns, As)
    ), Nested),
    flatten_pairs(Nested, Nodes, Arcs).

var_nodes(state-Var-Dom, NodeList, Arcs) :-
    config_node(Var, ConfigNode),
    entity_nodes(state, Var, Dom, EntityNodes, EntityArcs),
    NodeList = [ConfigNode|EntityNodes],
    Arcs = EntityArcs.

var_nodes(belief-Var-Dom, NodeList, Arcs) :-
    config_node(Var, ConfigNode),
    entity_nodes(belief, Var, Dom, EntityNodes, EntityArcs),
    NodeList = [ConfigNode|EntityNodes],
    Arcs = EntityArcs.

%%-----------------------------------------------------------------
%% Config node
%%-----------------------------------------------------------------
config_node(Var, node(Id,chance,labelized,Labels,none, config)) :-
    atomic_list_concat([config_,Var], Id),
    ( configurations(Var, Dicts)
    -> maplist(dict_label(Var), Dicts, Labels)
    ;  Labels = [] ).

dict_label(_Var, Dict, Label) :-
    dict_pairs(Dict, _, Pairs),
    findall(First, (
        member(_-Val, Pairs),
        atom_chars(Val, [First|_])
    ), Cs),
    atom_chars(Label, Cs).

%%-----------------------------------------------------------------
%% Entity entity nodes
%%-----------------------------------------------------------------
%entity_nodes/5
%   - Constructs entity nodes and their arcs for the influence diagram, representing the state or belief
%     about a variable for each player.
% Arguments:
%   +Kind: 'state' or 'belief'
%   +Var:  Variable name (e.g., status, role)
%   +Dom:  Domain of possible values for Var
%   -Nodes: List of node/6 terms for the diagram
%   -Arcs:  List of arc/2 terms for the diagram


% entity_nodes(state, Var, Dom, Nodes, Arcs):
%   - For each player, creates a node representing the value of Var (e.g., status) for that player.
%   - Each node is of type 'chance', with possible values Dom.
%   - If the value is observed (obs(state, Var, P, Val)), it is set as evidence; otherwise, evidence is 'none'.
%   - Also creates arcs from the configuration node for Var to each entity node.
entity_nodes(state, Var, Dom, Nodes, Arcs) :-
    obs(context, players, _, Players),
    atomic_list_concat([config,Var], '_', ConfigId),
    findall(node(Id, chance, labelized, Dom, Evidence, state_entity),
      ( member(P, Players),
        atomic_list_concat([P,'_',Var], Id),
        ( obs(state, Var, P, Val) -> Evidence = Val ; Evidence = none )
      ),
      Nodes),
    findall(arc(ConfigId, EntityId),
      ( member(P, Players),
        atomic_list_concat([P,'_',Var], EntityId)
      ),
      Arcs).


% entity_nodes(belief, Var, Dom, Nodes, Arcs):
%   - For each player, creates a node representing the belief about Var (e.g., role) for that player.
%   - Each node is of type 'chance', with possible values Dom, and no evidence.
%   - For each player, also creates an entropy node (type 'entropy', values in [0.0, 0.1, ..., 1.0]) to represent
%     uncertainty about the belief.
%   - Arcs are created from the configuration node for Var to each entity node.
entity_nodes(belief, Var, Dom, Nodes, Arcs) :-
    obs(context, players, _, Players),
    atomic_list_concat([config, Var], '_', ConfigId),
    findall(node(EntId, chance, labelized, Dom, none, belief_entity),
      ( member(P, Players),
        format(atom(EntId), '~w_~w', [P,Var])
      ),
      EntNodes),

    EntropyMin = 0.0,
    EntropyMax = 1.0,
    EntropyStep = 0.1,
    generate_vals(EntropyMin, EntropyMax, EntropyStep, EntropyTicks),

    findall(node(HId, entropy, numericaldiscrete, EntropyTicks, none, entropy),
      ( member(P, Players),
        format(atom(HId), '~w_~w_H', [P,Var])
      ),
      HNodes),
    append(EntNodes, HNodes, Nodes),

    findall(arc(ConfigId, EntId),
      ( member(P, Players),
        format(atom(EntId), '~w_~w', [P,Var])
      ),
      ArcConfigEnt),

    Arcs = ArcConfigEnt.

%%----------------------------------------------------------------
%% Action nodes
%%----------------------------------------------------------------
% graph_actions(-Nodes, -Arcs)
%   - Constructs all action-related nodes and arcs for the influence diagram.
%   - For each action available to the agent (based on action/6 facts), builds decision/action nodes,
%     their dependencies, and associated metric/utility nodes.
%   - Also integrates intention and justification nodes into the graph.
%   - Returns:
%       * Nodes: List of node/6 terms for all action, intention, and justification nodes.
%       * Arcs:  List of arc/2 terms representing dependencies between these nodes.

graph_actions(Nodes, Arcs) :-
    obs(context, self, _, Self),
    
    findall(VarType-Var,
        ( action(Term, VarType, Var, _Metric, _),
          Term =.. [_Name, Self, _Target]
        ),
        RawPairs),
    sort(RawPairs, Pairs),

    findall(Ns-As,
        ( member(VarType-Var, Pairs),
          build_action(VarType, Var, Ns, As)
        ),
        Nested),

    graph_intentions(IntentNodes, IntentArcs), % Intentions

    
    graph_justifications(JustNodes, JustArcs), % Justifications


    flatten_pairs(Nested,        ActionNodes, ActionArcs),

    append(ActionNodes,  IntentNodes, TmpNodes1),
    append(TmpNodes1,    JustNodes,   AllNodes),

    append(ActionArcs,   IntentArcs,  TmpArcs1),
    append(TmpArcs1,     JustArcs,    AllArcs),

    Nodes = AllNodes,
    Arcs  = AllArcs.

% build_action(+VarType, +Var, -Nodes, -Arcs)
%   - Helper predicate for graph_actions/2.
%   - For a given variable type (state/belief) and variable name, builds:
%       * The main decision node for the action (e.g., activity_status).
%       * The foreseen configuration node (e.g., config_status_foreseen).
%       * Metric/utility nodes for each relevant metric (e.g., desirability, information).
%       * All arcs connecting these nodes.
%


%   - For state actions:
%       * Decision node represents the agent's choice (e.g., kill, accuse, support).
%       * Foreseen config node represents the predicted outcome after the action.
%       * Metric chains evaluate the desirability or other metrics of the outcome.
build_action(state, Var, Nodes, Arcs) :-
    obs(context, self, _, Self),

    atomic_list_concat([activity, Var], '_', ActId),
    findall(ActionId,
        ( action(Term, state, Var, _Metric, _),
          Term =.. [Name, Self, Target],
          atomic_list_concat([Name,Target], '_', ActionId)
        ),
        RawLabels),
    sort(RawLabels, Labels),
    ActNode = node(ActId, decision, labelized, Labels, none, state_activity),

    atomic_list_concat([config, Var, foreseen], '_', ForeId),
    configurations(Var, ConfigDicts),
    maplist(dict_label(Var), ConfigDicts, ForeLabels),
    ForeNode = node(ForeId, chance, labelized, ForeLabels, none, config_foreseen),

    atomic_list_concat([config, Var], '_', CurrCfgId),
    ArcsTmp = [arc(CurrCfgId, ForeId), arc(ActId, ForeId)],

    findall(Metric,
        action(_Term, state, Var, Metric, _),
        MetricsTmp),
    sort(MetricsTmp, Metrics),

    build_metric_chains(Metrics, Var, ActId, ForeId, MetricNodesTmp, MetricArcsTmp),
    sort(MetricNodesTmp, MetricNodes),
    sort(MetricArcsTmp, MetricArcs),

    Nodes = [ActNode, ForeNode | MetricNodes],
    append(ArcsTmp, MetricArcs, Arcs).


%   - For belief actions:
%       * Decision node represents the agent's choice (e.g., see).
%       * Utility nodes represent information gain or other belief-related metrics.
%       * Arcs from entropy nodes (uncertainty) to the decision node.
build_action(belief, Var, Nodes, Arcs) :-
    obs(context, self, _, Self),

    atomic_list_concat([activity, Var], '_', ActId),
    findall(ActionId,
        ( action(Term, belief, Var, _Metric, _),
          Term =.. [Name, Self, Target],
          atomic_list_concat([Name,Target], '_', ActionId)
        ),
        RawLabels),
    sort(RawLabels, Labels),
    ActNode = node(ActId, decision, labelized, Labels, none, belief_activity),

    obs(context, players, _, Players),
    findall(arc(EntropyId, ActId),
        ( member(P, Players),
          format(atom(EntropyId), '~w_~w_H', [P, Var])
        ),
        InArcs),

    findall(Metric, action(_, belief, Var, Metric, _), Metrics0),
    sort(Metrics0, Metrics),

    findall(UNode, (
        member(M, Metrics),
        atomic_list_concat([utility, M], '_', UtilId),
        metric(M, _Vars, Ticks, [Min, Max], _Type),
        generate_vals(Min, Max, Ticks, Vals),
        UNode = node(UtilId, information, numericaldiscrete, Vals, none, belief_utility)
    ), UNodes0),
    sort(UNodes0, UNodes),

    findall(arc(ActId, UtilId), (
        member(M, Metrics),
        atomic_list_concat([utility, M], '_', UtilId)
    ), UArcs0),
    sort(UArcs0, UArcs),

    Nodes = [ActNode | UNodes],
    append(InArcs, UArcs, Arcs).


%%----------------------------------------------------------------
%% Intention nodes
%%----------------------------------------------------------------

% graph_intentions(-Nodes, -Arcs)
%   - Constructs intention nodes and their arcs for the influence diagram.
%   - For each meta_action, builds nodes representing the planner's model of other agents' intentions.
%   - Aggregates intentions across agents and actions, and connects them to obtainability nodes.
%   - Returns:
%       * Nodes: List of node/6 terms for all intention and aggregator nodes.
%       * Arcs:  List of arc/2 terms representing dependencies between these nodes.
graph_intentions(Nodes, Arcs) :-

    %intention nodes
    findall(ind(Node, ArcL, ExtAct, ExtTgt, Vars, ActVar, ActionTerm),
      ( action(ActionTerm, _, ActVar, _, _),
        meta_action(ActionTerm, _, Ext, Vars, _, obtainability),
        Ext =.. [ExtAct, Other, ExtTgt],
        build_intention(ExtAct, Other, ExtTgt, Vars, Node, ArcL)
      ),
      IndPairs),

    % intention aggregators
    findall(ind(Pid, ExtAct, ExtTgt, ActVar),
            member(ind(node(Pid,_,_,_,_,_),_,ExtAct,ExtTgt,_,ActVar,_), IndPairs),
            Flat),

    ( setof(ExtAct-ExtTgt,
            P^(member(ind(P,ExtAct,ExtTgt,_),Flat)),
            Keys0)
    -> Keys = Keys0
    ;  Keys = []
    ),

    findall(sum(SNode,SArcs,ExtAct,ExtTgt,ActVarsU), (
        member(ExtAct-ExtTgt, Keys),

        findall(PidX,
                member(ind(PidX,ExtAct,ExtTgt,_), Flat),
                ParentsDup),
        sort(ParentsDup, Parents),
        findall(AV,
                member(ind(_,ExtAct,ExtTgt,AV), Flat),
                AVDup),
        sort(AVDup, ActVarsU),

        build_intention_aggregator(ExtAct, ExtTgt, Parents, SNode, SArcs)
    ), SumPairs),

    findall(ExtAct-ExtTgt-SelfAct-SelfTgt,
        ( member(ind(_,_,ExtAct,ExtTgt,_,_,ActionTerm), IndPairs),
          ActionTerm =.. [SelfAct, _, SelfTgt]
        ),
        RawMap),
    sort(RawMap, Map),

    findall(NodesOb-ArcsOb,
      ( member(sum(SNode,_,ExtAct,ExtTgt,ActVars), SumPairs),
        SNode = node(SID,_,_,_,_,_),
        member(ExtAct-ExtTgt-SelfAct-SelfTgt, Map),
        build_obtainability(SelfAct, SelfTgt, SID, ActVars,
                            NodesOb, ArcsOb)
      ),
      ObPairs),

    append(IndPairs,  SumPairs, Raw1),
    append(Raw1,      ObPairs , Raw),

    findall(N-A,
      ( member(T, Raw),
        ( T = ind(N,A,_,_,_,_,_)
        ; T = sum(N,A,_,_,_)
        ; T = (N-A)
        )
      ),
      PairList),

    flatten_pairs(PairList, BaseNodes, BaseArcs),

    obs(context, self, _, Self),
    fallback_obtainability(Self, FbNodes, FbArcs),

    append(BaseNodes, FbNodes, Nodes),
    append(BaseArcs,  FbArcs,  Arcs).


% build_intention/7
%   - For a given external action, agent, target, and variable list, builds:
%       * The intention node (e.g., intend_b_protect_c).
%       * Arcs from relevant configuration nodes to the intention node.
build_intention(Action, Other, Target, Vars,
        node(Id, chance, labelized, [yes,no], none, intention),
        Arcs) :-
    format(atom(Id), 'intend_~w_~w_~w', [Other, Action, Target]),
    findall(arc(CfgId, Id),
            ( member(Var, Vars),
              atomic_list_concat([config, Var], '_', CfgId) ),
            Arcs).


% build_intention_aggregator/5
%   - Aggregates multiple intention nodes for the same external action/target pair.
%   - Produces a node representing the combined probability of that intention.
%   - Arcs connect all relevant intention nodes to the aggregator.
build_intention_aggregator(Action, Target, Parents,
        node(Id, chance, numericaldiscrete, Ticks, none, intention_aggregator),
        Arcs) :-
    generate_vals(0.0, 1.0, 0.1, Ticks),
    format(atom(Id), 'intend_~w_~w', [Action, Target]),
    findall(arc(P, Id), member(P, Parents), Arcs).


% build_obtainability/6
%   - Connects intention aggregator nodes and agent action nodes to obtainability and utility nodes.
%   - Used to model how the intentions of others affect the agent's ability to achieve outcomes.
build_obtainability(Action, Target, IntendId, ActVars,
                    [ObNode, UNode], Arcs) :-

    generate_vals(0.0, 1.0, 0.1, Ticks),

    format(atom(ObId),  'obtainability_~w_~w', [Action,Target]),
    format(atom(UId),   'util_obtainability_~w_~w', [Action,Target]),

    ObNode = node(ObId, chance, numericaldiscrete, Ticks,
                  none, obtainability),

    UNode  = node(UId, utility, numericaldiscrete, Ticks,
                  none, obtainability_utility),

    Arcs1 = [arc(IntendId, ObId)],

    findall(arc(ActNode, ObId),
            ( member(Var, ActVars),
              atomic_list_concat([activity,Var], '_', ActNode) ),
            Arcs2),

    Arcs3 = [arc(ObId, UId)],

    append([Arcs1, Arcs2, Arcs3], Arcs).

% Utility fallback for actions with maximum obtainability (no meta-actions)
fallback_obtainability(Self, Nodes, Arcs) :-
    generate_vals(0.0, 1.0, 0.1, Ticks),
    findall([ObNode, UtNode, arc(ObId, UtId)],
      ( action(ActTerm, _VarType, _Var, _Metric, _),
        ActTerm =.. [ActName, Self, Target],
        ground(Target),                     % assicura ID ground
        \+ has_meta_action(ActTerm),        % ← test corretto
        format(atom(ObId), 'obtainability_~w_~w', [ActName,Target]),
        format(atom(UtId), 'util_obtainability_~w_~w',[ActName,Target]),
        ObNode = node(ObId, chance,  numericaldiscrete, Ticks, 1.0, obtainability),
        UtNode = node(UtId, utility, numericaldiscrete, Ticks, none, obtainability_utility)
      ),
      Triples),
    findall(N, (member([N,_,_],Triples); member([_,N,_],Triples)), Nodes),
    findall(A,  member([_,_,A],Triples), Arcs).

has_meta_action(SelfActTerm) :-
    functor(SelfActTerm,F,A),
    functor(Head,F,A),
    clause(meta_action(Head,_,_,_,_,obtainability), _), !.

%%----------------------------------------------------------------
%% Build metric chains
%%----------------------------------------------------------------

% build_metric_chains(+Metrics, +Var, +ActId, +ForeId, -Nodes, -Arcs)
%   - Recursively constructs the evaluation, delta, and utility nodes for each metric in the influence diagram.
%   - For each metric M:
%       * Creates:
%           - EvalNode:      node for evaluating the metric on the current configuration.
%           - EvalFNode:     node for evaluating the metric on the foreseen configuration.
%           - DeltaNode:     node representing the difference between EvalNode and EvalFNode.
%           - UtilNode:      utility node for the metric.
%       * Connects nodes with arcs:
%           - From EvalNode and EvalFNode to DeltaNode.
%           - From DeltaNode to UtilNode.
%           - From relevant config nodes to EvalNode and EvalFNode.
%       * Handles correct parentage for foreseen and current config nodes.
%   - Recursively processes the rest of the metrics list.
%   - Outputs:
%       * Nodes: All created node/6 terms for the metric chain.
%       * Arcs:  All created arc/2 terms for the metric chain.
build_metric_chains([], _, _, _, [], []).
build_metric_chains([M|Ms], Var, ActId, ForeId, Nodes, Arcs) :-
    atomic_list_concat([eval, M],           '_', EvalId),
    atomic_list_concat([eval, M, foreseen], '_', EvalFId),
    atomic_list_concat([delta, M],          '_', DeltaId),
    atomic_list_concat([utility, M],        '_', UtilId),
    
    metric(M, Vars, Ticks, [Min, Max], _Type),
    
    generate_vals(Min, Max, Ticks, Vals),
    generate_delta_vals(Vals, DeltaVals),

    EvalNode  = node(EvalId,  chance, numericaldiscrete, Vals, none, eval),
    EvalFNode = node(EvalFId, chance, numericaldiscrete, Vals, none, eval_foreseen),
    UtilNode  = node(UtilId,  utility, numericaldiscrete, DeltaVals, none, state_utility),
    DeltaNode = node(DeltaId, chance, numericaldiscrete, DeltaVals, none, delta),

    EdD  = [arc(EvalId, DeltaId), arc(EvalFId, DeltaId)],
    EdU  = [arc(DeltaId, UtilId)],

    findall(arc(CId, EvalId), (
        member(V, Vars),
        atomic_list_concat([config, V], '_', CId)
    ), EvalArcs),

    findall(E, (
        member(V, Vars),
        ( V == Var ->
            E = arc(ForeId, EvalFId)
        ;
            atomic_list_concat([config, V], '_', CId),
            E = arc(CId, EvalFId)
        )
    ), EvalFArcs),

    append(EvalArcs, EvalFArcs, EdIn),
    append([EdD, EdU, EdIn], EAll),
    NodesM = [EvalNode, EvalFNode, DeltaNode, UtilNode],

    build_metric_chains(Ms, Var, ActId, ForeId, RNodes, RArcs),
    append(NodesM, RNodes, Nodes),
    append(EAll,   RArcs,  Arcs).

flatten_pairs(Pairs, FlatA, FlatB) :-
    findall(X,
      ( member(Ns-_, Pairs),
        ( is_list(Ns) -> flatten(Ns, Tmp), member(X, Tmp)
        ;                X = Ns )
      ),
      FlatA0),
    findall(Y,
      ( member(_-As, Pairs),
        ( is_list(As) -> flatten(As, Tmp), member(Y, Tmp)
        ;                Y = As )
      ),
      FlatB0),
    flatten(FlatA0, FlatA),
    flatten(FlatB0, FlatB).

%%-----------------------------------------------------------------
%% Justification nodes
%%-----------------------------------------------------------------
% graph_justifications(-Nodes, -Arcs)
%   - Constructs justification nodes and their arcs for the influence diagram.
%   - For each JUSTIFIABLE action, builds nodes representing the justifiability of that action.
%   - Connects action nodes to justifiability nodes, and justifiability nodes to utility nodes.
%   - Returns:
%       * Nodes: List of node/6 terms for all justifiability and justifiability utility nodes.
%       * Arcs:  List of arc/2 terms representing dependencies between these nodes.

graph_justifications(Nodes, Arcs) :-
    obs(context, self, _, Self),

    findall(A-Tgt, (
        action(Term, _VType, _Var, _M, _),
        Term =.. [A, Self, Tgt]
        %justifiable(A)
    ), RawPairs),
    sort(RawPairs, Pairs),   

    findall(Ns-As, (
        member(A-T, Pairs),
        build_justification(A, Self, T, Ns, As)
    ), Nested),

    flatten_pairs(Nested, Nodes, Arcs).

% build_justification/5
%   - For a given action, agent, and target, builds:
%       * The justifiability node (e.g., justif_accuse_b).
%       * The justifiability utility node (e.g., utility_justif_accuse_b).
%       * Arcs from the action node to the justifiability node, and from the justifiability node to the utility node.
build_justification(ActionStr, Self, Target,
                    [JNode, UJNode],
                    [arc(ActNode, JId),
                     arc(JId,     JUId)]) :-
    atom_string(ActionAtom, ActionStr),

    Term =.. [ActionAtom, Self, Target],
    action(Term, _VarType, Var, _Metric, _),

    atomic_list_concat([activity, Var], '_', ActNode),

    format(atom(JId),   'justif_~w_~w',            [ActionAtom, Target]),
    format(atom(JUId),  'utility_justif_~w_~w',    [ActionAtom, Target]),

    metric(justifiability, _Vars, Step, [Min,Max], _Type),
    generate_vals(Min, Max, Step, Ticks),

    JNode  = node(JId,  chance,  numericaldiscrete, Ticks, none, justifiability),
    UJNode = node(JUId, utility, numericaldiscrete, Ticks, none, justifiability_utility).

%%-----------------------------------------------------------------
%% Utility nodes weight
%%-----------------------------------------------------------------
% Utility node weights:
%   - Specifies the relative importance (weight) of each utility node type in the influence diagram.
%   - Used when aggregating or scoring utilities for decision making.
%   - Each weight/2 fact assigns a weight to a utility node tag.

:- dynamic weight/2.

weight(obtainability_utility, 0.4).
weight(state_utility, 1).
weight(belief_utility, 1).
weight(justifiability_utility, 0.5).

%%-----------------------------------------------------------------
%% CPTs
%%-----------------------------------------------------------------
% CPTs (Conditional Probability Tables):
%   - Define the probability distributions for each chance node in the influence diagram.
%   - Used to specify how the value of a node depends on its parent nodes.
%   - Each cpt/2 fact associates a node ID with its probability table.
%   - CPTs are populated automatically for all relevant nodes after the diagram structure is built.

:- dynamic cpt/2.

%% CPT Population
populate_cpts :-
    retractall(cpt(_,_)),
    forall(
        node(Id,Type,VarT,Vals,Evid,Tag),
        (
            ( Type = decision ; Tag = belief_utility ; Tag = state_entity ; Tag = entropy ; Evid \= none)
            -> true
            ;  
               populate_cpt(node(Id, Type, VarT, Vals, Evid, Tag))
        )
    ).

% populate_cpt(node(Id, chance, numericaldiscrete, DeltaVals, _, delta))
%   - Populates the CPT (Conditional Probability Table) for a "delta" node in the influence diagram.
%   - For each combination of parent values (current and foreseen metric evaluations), computes the difference (delta).
%   - Finds the closest allowed tick in DeltaVals and assigns a one-hot probability distribution to that tick.
%   - The resulting table maps each parent value combination to a probability distribution over possible delta values.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, numericaldiscrete, DeltaVals, _, delta)) :-
    atomic_list_concat([delta, Metric], '_', Id),

    parents_of(Id, [EvalId, EvalFId]),
    node_values(EvalId , EvalVals),
    node_values(EvalFId, EvalValsF),

    cartesian_product([EvalVals, EvalValsF], Combos),

    findall(Row-DictProbs, (
        member([Vnow, Vfur], Combos),

        D is Vfur - Vnow,
        closest(D, DeltaVals, ClosestTick),
        one_hot(DeltaVals, ClosestTick, Probs),
        pairs_keys_values(DictProbs, DeltaVals, Probs),

        dict_create(Row, row,
                    [ EvalId   = Vnow,
                      EvalFId  = Vfur ]),

        Row-DictProbs = Row-DictProbs
    ), Table),

    assertz(cpt(Id, Table)).

% populate_cpt(node(Id, utility, _, _, _, state_utility))
%   - Populates the CPT (Conditional Probability Table) for a "state_utility" utility node in the influence diagram.
%   - For each possible value of the parent delta node, creates a row mapping that value to itself as the utility.
%   - The resulting table maps each parent value (delta) to the same utility value.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, utility, _, _, _, state_utility)) :-
    atomic_list_concat([utility, Metric], '_', Id),
    parents_of(Id, ParentIds),
    atomic_list_concat([delta, Metric], '_', DeltaParent),
    member(DeltaParent, ParentIds),
    node_values(DeltaParent, DeltaLabels),
    findall(RowDict-Val, (
        member(Label, DeltaLabels),
        term_to_atom(DeltaParent, Key),
        dict_create(RowDict, row, [Key=Label]),
        Val = Label
    ), Table),
    assertz(cpt(Id, Table)).

populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, eval)) :-
    atomic_list_concat([eval, Metric], '_', Id),
    metric(Metric, Vars, _, _, _),

    obs(context, players, _, Names),

    parents_of(Id, ParentIds),
    findall(Var-ParentId-IsF, (
        member(Var, Vars),
        atom_concat(config_, Var, Base),
        ( atom_concat(Base, '_foreseen', ParentId),
          member(ParentId, ParentIds)
        -> IsF = true
        ;  ParentId = Base,
          member(ParentId, ParentIds),
          IsF = false )
    ), VarsInfo),

    findall(Labels,
            ( member(_Var-ParentId-_, VarsInfo),
              node_values(ParentId, Labels) ),
            LabelsLists),

    cartesian_product(LabelsLists, Combos),
    obs(context, self, _, Self),

    findall(RowDict-ProbsDict, (
        member(LabelCombo, Combos),   
        
        findall(Var-Dict, (
            nth0(I, LabelCombo, Lbl),
            nth0(I, VarsInfo, Var-_-_),
            var_domain(Var, Dom),
            label_dict(Lbl, Names, Dom, Dict)
        ), Pairs),
        dict_create(Bundle0, bundle, Pairs),
        put_dict(alpha, Bundle0, 0, Bundle),

        compute_metric(Metric, Self, Bundle, Value),
        closest(Value, Vals, Closest),

        one_hot(Vals, Closest, Probs),
        pairs_keys_values(RawPairs, Vals, Probs),
        maplist(num_key_to_atom, RawPairs, AtomPairs),
        dict_pairs(ProbsDict, probs, AtomPairs),

        findall(ParentId=Lbl,
                (   
                    nth0(I, VarsInfo, Varj-ParentId-_),
                    nth0(I, LabelCombo, Lbl) ), 
                RowPairs),
        dict_create(RowDict, row, RowPairs)
    ), Table),

    assertz(cpt(Id, Table)).

% populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, eval))
%   - Populates the CPT (Conditional Probability Table) for an "eval" node in the influence diagram.
%   - For each possible combination of parent configuration labels, builds a bundle representing the configuration.
%   - Computes the metric value for the bundle and finds the closest allowed tick in Vals.
%   - Assigns a one-hot probability distribution to that tick.
%   - The resulting table maps each parent value combination to a probability distribution over possible metric values.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, eval_foreseen)) :-

    atomic_list_concat([eval, Metric, foreseen], '_', Id),
    metric(Metric, Vars, _, _, _),

    obs(context, players, _, Names),

    parents_of(Id, ParentIds),
    findall(Var-ParentId-IsF, (
        member(Var, Vars),
        atom_concat(config_, Var, Base),
        ( atom_concat(Base, '_foreseen', ParentId),
          member(ParentId, ParentIds)
        -> IsF = true
        ;  ParentId = Base,
          member(ParentId, ParentIds),
          IsF = false )
    ), VarsInfo),

    findall(Labels,
            ( member(_Var-ParentId-_, VarsInfo),
              node_values(ParentId, Labels) ),
            LabelsLists),

    cartesian_product(LabelsLists, Combos),
    obs(context, self, _, Self),

    findall(RowDict-ProbsDict, (
        member(LabelCombo, Combos),
            
        findall(Var-Dict, (
            nth0(I, LabelCombo, Lbl),
            nth0(I, VarsInfo, Var-_-_),
            var_domain(Var, Dom),
            label_dict(Lbl, Names, Dom, Dict)
        ), Pairs),
        dict_create(Bundle0, bundle, Pairs),
        
        put_dict(alpha, Bundle0, 1, Bundle),

        compute_metric(Metric, Self, Bundle, Value),
        closest(Value, Vals, Closest),
        one_hot(Vals, Closest, Probs),

        pairs_keys_values(RawPairs, Vals, Probs),
        maplist(num_key_to_atom, RawPairs, AtomPairs),
        dict_pairs(ProbsDict, probs, AtomPairs),

        findall(ParentId=Lbl,
                ( nth0(I, VarsInfo, _Var-ParentId-_),
                  nth0(I, LabelCombo, Lbl) ),
                RowPairs),
        dict_create(RowDict, row, RowPairs)
    ), Table),

    assertz(cpt(Id, Table)).


% populate_cpt(node(Id, chance, labelized, Vals, _, config))
%   - Populates the CPT (Conditional Probability Table) for a "config" node in the influence diagram.
%   - For each possible parent row, assigns a uniform probability distribution over all possible configuration values.
%   - The resulting table maps each parent value combination to a uniform probability distribution over Vals.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, labelized, Vals, _, config)) :-
    uniform_probs(Vals, Prob),
    parent_rows(Id, RowDicts),
    findall(RowDict-ProbsDict,
        ( member(RowDict, RowDicts),
          copy_term(Prob, ProbList),
          pairs_keys_values(ProbsDict, Vals, ProbList)
        ), Table),
    assertz(cpt(Id, Table)).


% populate_cpt(node(Id, chance, labelized, Vals, _, belief_entity))
%   - Populates the CPT (Conditional Probability Table) for a "belief_entity" node in the influence diagram.
%   - For each possible configuration label, extracts the character for the entity and matches it to possible values.
%   - Assigns probability 1.0 to the value whose first character matches, 0.0 otherwise (one-hot).
%   - The resulting table maps each parent configuration label to a probability distribution over Vals.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, labelized, Vals, _, belief_entity)) :-
    atomic_list_concat([PlayerNameAtom, VarAtom], '_', Id),
    atom_string(PlayerName, PlayerNameAtom),
    atom_string(Player, PlayerName),
    obs(context, player_index, Player, Index),
    parents_of(Id, [CfgIn]),
    node(CfgIn, chance, labelized, CfgVals, _, _),
    findall(RowDict-ProbsDict, (
        member(CurrLbl, CfgVals),
        atom_chars(CurrLbl, Chars),
        nth0(Index, Chars, Char),
        findall(Prob, (
            member(Val, Vals),
            ( first_char(Val, Char) -> Prob = 1.0 ; Prob = 0.0 )
        ), ProbList),
        dict_create(RowDict, row, [CfgIn=CurrLbl]),
        pairs_keys_values(ProbsDict, Vals, ProbList)
    ), Table),
    assertz(cpt(Id, Table)).


% populate_cpt(node(Id, chance, labelized, Vals, _, config_foreseen))
%   - Populates the CPT (Conditional Probability Table) for a "config_foreseen" node in the influence diagram.
%   - For each combination of parent configuration and action labels, applies the action to the configuration label.
%   - If the action is applicable, uses the resulting label; otherwise, keeps the current label.
%   - Assigns a one-hot probability distribution to the resulting label.
%   - The resulting table maps each parent value combination to a probability distribution over Vals.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, labelized, Vals, _, config_foreseen)) :-
    parents_of(Id, [CfgIn, Act]),
    node_values(CfgIn, CfgVals),
    node_values(Act,   ActVals),
    sub_atom(CfgIn, 7, _, 0, VarAtom),
    atom_string(Var, VarAtom),
    
    findall(RowDict-ProbsDict, (
        member(CurrLbl, CfgVals),
        member(ActLbl,  ActVals),
        ( apply_action(Var, CurrLbl, ActLbl, FutLbl)
        -> true
        ;  FutLbl = CurrLbl ),
        one_hot(Vals, FutLbl, ProbList),
        dict_create(RowDict, row, [CfgIn=CurrLbl, Act=ActLbl]),
        pairs_keys_values(ProbsDict, Vals, ProbList)
    ), Table),

    assertz(cpt(Id, Table)).


% populate_cpt(node(Id, chance, labelized, [yes,no], _, intention))
%   - Populates the CPT (Conditional Probability Table) for an "intention" node in the influence diagram.
%   - If the action is observed for the actor and target, sets intention to 'yes' deterministically.
%   - Otherwise, computes intention probabilities based on configuration nodes (soft population).
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, labelized, [yes,no], _, intention)) :-
    atomic_list_concat(['intend', ActorA, ActionA, TargetA], '_', Id),
    atom_string(Actor, ActorA),
    atom_string(Action, ActionA),
    atom_string(Target, TargetA),

    % Check if the action is observed, if so, set intention to yes (forcefully)
    ( obs(event, ActionAtom, Actor, Target),
      atom_string(ActionAtom, Action) ->
        retract(node(Id, chance, labelized, [yes,no], _, intention)),
        assertz(node(Id, chance, labelized, [yes,no], yes, intention))
    ;  % Otherwise, populate the intention node softly by exploring the configuration nodes
        populate_intention_soft(Id, Actor, Action, Target)
    ).


% populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, intention_aggregator))
%   - Populates the CPT for an "intention_aggregator" node in the influence diagram.
%   - Aggregates intention values from parent intention nodes.
%   - For each parent value combination, computes the ratio of 'yes' intentions among alive players.
%   - Assigns a one-hot probability distribution to the closest tick in Vals.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, intention_aggregator)) :-
    atom_concat('intend_', Rest, Id),
    atomic_list_concat([ActionAtom, TargetAtom], '_', Rest),
    atom_string(Action, ActionAtom),
    atom_string(Target, TargetAtom),

    parents_of(Id, ParentIds),
    maplist(node_values, ParentIds, Domains),
    cartesian_product(Domains, Combos),

    findall(P, obs(state, status, P, alive), Alive),
    length(Alive, NumAlive),
    ( NumAlive =:= 0 -> Denominator = 1 ; Denominator = NumAlive ),

    findall(RowDict - ProbsDict, (
        member(Combo, Combos),
        count_yes(Combo, YesCount),
        Ratio is YesCount / Denominator,
        closest(Ratio, Vals, ClosestTick),
        one_hot(Vals, ClosestTick, ProbList),
        pairs_keys_values(Pairs, ParentIds, Combo),
        dict_create(RowDict, row, Pairs),
        pairs_keys_values(ProbsDict, Vals, ProbList)
    ), Table),

    assertz(cpt(Id, Table)).


% populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, obtainability))
%   - Populates the CPT (Conditional Probability Table) for an "obtainability" node in the influence diagram.
%   - For each parent value combination (intention aggregator and action nodes), determines the obtainability value
%     based on the meta_action specification for the current action and target.
%   - If the action label matches the current action/target, uses the intention aggregator value (AggVal) directly
%     or its complement, depending on whether the meta_action optimization type is maximize or minimize.
%   - Otherwise, sets obtainability to 0.0.
%   - Assigns a one-hot probability distribution to the closest tick in Vals.
%   - The resulting table maps each parent value combination to a probability distribution over Vals.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, obtainability)) :-
    atom_concat('obtainability_', Rest, Id),
    atomic_list_concat([ActAtom, TgtAtom], '_', Rest),
    atom_string(SelfAct, ActAtom),
    atom_string(SelfTgt, TgtAtom),

    parents_of(Id, ParentIds),
    ParentIds = [AggId, ActivityId | _],
    ActNodes  = [ActivityId],
    maplist(node_values, ParentIds, Domains),
    cartesian_product(Domains, Combos),

    atom_concat('intend_', ExtRest, AggId),
    atomic_list_concat([ExtActAtom, ExtTgtAtom], '_', ExtRest),
    atom_string(ExtAct, ExtActAtom),
    atom_string(ExtTgt, ExtTgtAtom),

    ExtTerm =.. [ExtAct, _Other, ExtTgt],
    once( meta_action(ActionTerm, OptType, ExtTerm, _Vars, _Pairs, obtainability) ),
    obs(context, self, _, Self),
    ActionTerm =.. [SelfAct, Self, SelfTgt],

    findall(RowDict-ProbsDict, (
        member(ComboVals, Combos),
        pairs_keys_values(RowPairs, ParentIds, ComboVals),
        dict_create(RowDict, row, RowPairs),

        memberchk(AggId-AggVal, RowPairs),

        (   member(Aid, ActNodes),
            memberchk(Aid-Lbl, RowPairs),
            atomic_list_concat([ActLblAtom,TgtLblAtom], '_', Lbl),
            ActLblAtom == ActAtom,
            TgtLblAtom == TgtAtom
        ->  ( OptType == maximize
            -> Value is AggVal
            ;  Value is 1.0 - AggVal )
        ;   Value = 0.0
        ),

        closest(Value, Vals, Closest),
        one_hot(Vals, Closest, Probs),
        pairs_keys_values(PKVs, Vals, Probs),
        maplist(num_key_to_atom, PKVs, AtomPKVs),
        dict_pairs(ProbsDict, probs, AtomPKVs)
    ), Table),

    assertz(cpt(Id, Table)).

% populate_cpt(node(Id, utility, numericaldiscrete, _Vals, _, obtainability_utility))
%   - Populates the CPT (Conditional Probability Table) for an "obtainability_utility" utility node in the influence diagram.
%   - For each possible value of the parent obtainability node, creates a row mapping that value to itself as the utility.
%   - The resulting table maps each parent value (obtainability) to the same utility value.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, utility, numericaldiscrete, _Vals, _, obtainability_utility)) :-
    parents_of(Id, [ObPar]),
    node_values(ObPar, ObVals),

    findall(RowDict-UtilVal, (
        member(ObVal, ObVals),
        term_to_atom(ObPar, Key),
        dict_create(RowDict, row, [Key = ObVal]),
        UtilVal = ObVal 
    ), Table),

    assertz(cpt(Id, Table)).


% populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, justifiability))
%   - Populates the CPT (Conditional Probability Table) for a "justifiability" node in the influence diagram.
%   - For each possible value of the parent action node, checks if it matches the current action/target.
%   - If it matches, computes the justifiability metric for the action and target; otherwise, sets value to 0.0.
%   - Assigns a one-hot probability distribution to the closest tick in Vals.
%   - The resulting table maps each parent value combination to a probability distribution over Vals.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, chance, numericaldiscrete, Vals, _, justifiability)) :-
    sub_atom(Id, 7, _, 0, Rest),
    atomic_list_concat([ActAtom, TargetAtom], '_', Rest),
    atom_string(Action, ActAtom),
    atom_string(Target, TargetAtom),

    parents_of(Id, [ActPar]),
    node_values(ActPar, ActLabels),
                                 
    obs(context, self, _, Self),
    atomic_list_concat([ActAtom, TargetAtom], '_', WantedLabel),
    
    findall(RowDict-ProbsDict, (
        member(Label, ActLabels),
        ( Label == WantedLabel
            -> once( compute_metric(justifiability,
                                    _,
                                    _{ action:ActAtom,
                                    actor:Self,
                                    target:Target },
                                    Val0) )
        ;  Val0 = 0.0
        ),

        closest(Val0, Vals, Closest),
        one_hot(Vals, Closest, ProbList),
        pairs_keys_values(PKVs, Vals, ProbList),
        maplist(num_key_to_atom, PKVs, AtomPKVs),
        dict_pairs(ProbsDict, probs, AtomPKVs),
        dict_create(RowDict, row, [ActPar = Label])
    ), Table),

    assertz(cpt(Id, Table)).


% populate_cpt(node(Id, utility, numericaldiscrete, _Vals, _, justifiability_utility))
%   - Populates the CPT (Conditional Probability Table) for a "justifiability_utility" utility node in the influence diagram.
%   - For each possible value of the parent justifiability node, creates a row mapping that value to itself as the utility.
%   - The resulting table maps each parent value (justifiability) to the same utility value.
%   - Produces a cpt/2 fact.
populate_cpt(node(Id, utility, numericaldiscrete, _Vals, _, justifiability_utility)) :-
    parents_of(Id, [JustPar]),
    node_values(JustPar, JustVals),

    findall(RowDict-Val, (
        member(Label, JustVals),
        term_to_atom(JustPar, Key),
        dict_create(RowDict, row, [Key = Label]),
        Val = Label
    ), Table),

    assertz(cpt(Id, Table)).

% Extra predicate for populate_cpt intention node
populate_intention_soft(Id, Actor, Action, Target) :-
    parents_of(Id, ParentIds),
    member(CfgId, ParentIds),
    sub_atom(CfgId, 7, _, 0, VarAtom),
    atom_string(Var, VarAtom),
    var_domain(Var, Domain),
    node_values(CfgId, Labels),
    obs(context, players, _, Names),

    findall(Row-Probs, (
        member(Label, Labels),
        label_dict(Label, Names, Domain, Dict),
        put_dict(Var, _{action:Action, actor:Actor, target:Target}, Dict, Bundle),
        compute_metric(feasibility, _, Bundle, FeasibilityScore),
        YesP is FeasibilityScore,
        NoP is 1.0 - YesP,
        Probs = _{yes:YesP, no:NoP},
        dict_create(Row, row, [CfgId=Label])
    ), Table),

    assertz(cpt(Id, Table)).

%% Utils predicates for CPTs
var_domain(Var, Dom) :- var_def(_, Var, Dom).

generate_vals(Min, Max, Step, RoundedVals) :-
    generate_vals_aux(Min, Max, Step, Min, Vals),
    maplist(round_1_decimal, Vals, RoundedVals).

generate_vals_aux(Current, Max, _Step, _, []) :-
    Current > Max, !.
generate_vals_aux(Current, Max, Step, Min, [Current|Rest]) :-
    Next is Current + Step,
    generate_vals_aux(Next, Max, Step, Min, Rest).

round_1_decimal(X, R) :-
    R is round(X * 10) / 10.

generate_delta_vals(Vals, DeltaVals) :-
    findall(DR, (
        member(V1, Vals),
        member(V2, Vals),
        DR is V1 - V2
    ), RawD),
    maplist(round_1_decimal, RawD, RoundedD),
    sort(RoundedD, DeltaVals).

count_occurrences(Elements, List, Counts) :-
  maplist(count_occurrence(List), Elements, Counts).

count_occurrence(List, Element, Count) :-
  include(==(Element), List, Matches),
  length(Matches, Count).

total_count(Counts, Total) :- sum_list(Counts, Total).

probability(Total, Count, P) :- Total > 0 -> P is Count / Total ; P = 0.0.

log2(X, L) :- L is log(X) / log(2).

entropy(Ps, H) :-
    maplist(entropy_term, Ps, Terms),
    sum_list(Terms, H).

entropy_term(P, T) :- ( P =:= 0.0 -> T = 0.0 ; log2(P, L), T is -P * L).

closest(Value, List, Closest) :-
    maplist(dist(Value), List, Dists),
    min_member(Min, Dists),
    nth0(Index, Dists, Min),
    nth0(Index, List, Closest).

dist(X, Y, D) :- D is abs(X - Y).

node_values(Id, Vals) :-
    node(Id, _Type, _VarT, Vals, _Evid, _Tag).

parents_of(Id, Parents) :-
    findall(P, arc(P, Id), Parents).

parent_rows(Id, RowDicts) :-
    parents_of(Id, Parents),
    ( Parents = [] ->
        RowDicts = [_{}]
    ; maplist(node_values, Parents, Domains),
      cartesian_product(Domains, Combos),
      findall(RowDict,
        ( member(RowVals, Combos),
            maplist(pair_key_val, Parents, RowVals, Pairs),
            dict_create(RowDict, row, Pairs)
        ),
        RowDicts)
    ).

pair_key_val(Key, Val, Key-Val).

parent_lbl_kv(ParentId-_, Label, ParentId=Label).  

uniform_probs(Vals, ProbList) :-
    length(Vals,N), Prob is 1/N,
    length(ProbList,N),
    maplist(=(Prob), ProbList).

first_char(Atom, Char) :-
    atom_chars(Atom,[Char|_]).

one_hot(Vals, TargetLbl, ProbList) :-
    length(Vals, N),
    nth0(Pos, Vals, TargetLbl),
    zeros_list(N, Zeros),
    replace_nth0(Pos, Zeros, 1.0, ProbList).

zeros_list(0, []).
zeros_list(N, [0.0|Rest]) :-
    N > 0,
    N1 is N - 1,
    zeros_list(N1, Rest).

replace_nth0(0, [_|Tail], Element, [Element|Tail]).
replace_nth0(Index, [Head|Tail], Element, [Head|NewTail]) :-
    Index > 0,
    Index1 is Index - 1,
    replace_nth0(Index1, Tail, Element, NewTail).

merge_dicts(Dicts, Merged) :-
    foldl(dict_union, Dicts, _{}, Merged).

dict_union(D1, D2, Merged) :-
    put_dict(D1, D2, Merged).

label_dict(Label, Names, Domain, Dict) :-
    atom_chars(Label, Cs),
    maplist(char_to_val(Domain), Cs, Vals),
    pairs_keys_values(Pairs, Names, Vals),
    dict_create(Dict, config, Pairs).

char_to_val(Domain, Char, Val) :-
    member(Val, Domain),
    atom_chars(Val, [Char|_]), !.

count_yes(Combo, Count) :-
    include(==(yes), Combo, YesList),
    length(YesList, Count).

average(List, Avg) :- sum_list(List, Sum), length(List, N), (N > 0 -> Avg is Sum / N ; Avg = 0.0).


%% Action transitions (helpers for CPTs)
% action_transitions(+ActLabel, +Var, -Pairs)
%   - Given an action label (e.g., 'kill_b'), a variable (e.g., status), and the current agent,
%     finds the corresponding action/6 declaration and extracts the list of state transition pairs (Pairs).
%   - Used to determine how an action changes the state variable for a specific target.

% apply_action(+Var, +CurrLbl, +ActLbl, -FutLbl)
%   - Applies the effect of an action (ActLbl) to a configuration label (CurrLbl) for variable Var.
%   - Looks up the transition pairs for the action, finds the target index, and applies the transition
%     only to the relevant character in the label (representing the target player).
%   - Returns the resulting label (FutLbl) after the action is applied.

% apply_pair(+Pairs, +TargetIdx, +Char, -Result)
%   - Helper for apply_action/4.
%   - For each character in the label, if its index matches the target index, applies the transition
%     (using Pairs); otherwise, leaves the character unchanged.

% pair_to_char_pair(+S1-S2, -C1-C2)
%   - Converts a symbolic state transition pair (e.g., 'alive-dead') to a character pair (e.g., 'a'-'d').
%   - Used to match and apply transitions at the character level in configuration labels.

action_transitions(ActLabel, Var, Pairs) :-
    atomic_list_concat([Name,TargetAtom], '_', ActLabel),
    atom_string(Target, TargetAtom),
    obs(context, self, _, Self),
    Term  =.. [Name, Self, Target],
    action(Term, state, Var, _Metric, Pairs), !.

apply_action(Var, CurrLbl, ActLbl, FutLbl) :-
    action_transitions(ActLbl, Var, SymbolPairs),
    maplist(pair_to_char_pair, SymbolPairs, CharPairs),
    atomic_list_concat([_, TargetAtom], '_', ActLbl),
    atom_string(TargetStr, TargetAtom),
    obs(context, player_index, TargetStr, TargetIndex),
    atom_chars(CurrLbl, CsIn),
    nb_setval(curr_index, 0),
    maplist(apply_pair(CharPairs, TargetIndex), CsIn, IndexedOut),
    nb_delete(curr_index),
    atom_chars(FutLbl, IndexedOut).

apply_pair(Pairs, TargetIdx, Char, Result) :-
    nb_getval(curr_index, Index),
    ( Index =:= TargetIdx ->
        ( member(Char-Result, Pairs) -> true ; Result = Char )
    ; Result = Char ),
    NewIndex is Index + 1,
    nb_setval(curr_index, NewIndex).
    
pair_to_char_pair(S1-S2, C1-C2) :-
    atom_chars(S1, [C1|_]),
    atom_chars(S2, [C2|_]).        


%%-----------------------------------------------------------------
%% Export influence diagram to JSON
%%-----------------------------------------------------------------
% Exports the constructed influence diagram (nodes and arcs) to JSON format.
% Collects all node and arc definitions, including CPTs and weights, and writes them as a JSON object.
node_json(_{ id:Id, node_type:Type, var_type:VarT,
             values:Vals, evidence:E, weight:W, tag:Tag, cpt:C }) :-
  node(Id,Type,VarT,Vals,E,Tag),
  ( Type == utility -> ( weight(Tag, W) -> true ; W = 1.0 ) ; W = 1.0 ),
  ( cpt(Id,Table) ->
      ( sanitize_cpt(Table,C) -> true
      ; format("sanitize failed for ~w~n", [Id]), fail )
  ; C = []
  ).

arc_json(_{ from:F, to:T }) :-
  arc(F,T).

is_node(Term) :- functor(Term, node, 5).

sanitize_cpt(PairTable, JsonTable) :-
    maplist(pair_to_jsondict, PairTable, JsonTable).

pair_to_jsondict(Row-ProbsRaw, _{row:Row, probs:ProbsDict}) :-
    ( is_list(ProbsRaw)
    -> maplist(num_key_to_atom, ProbsRaw, AtomPairs),
       dict_pairs(ProbsDict, probs, AtomPairs)
    ;  ProbsDict = ProbsRaw
    ).

num_key_to_atom(K-V, AKey-V) :-
    term_to_atom(K, AKey).

build_influence_diagram(Dict) :-
    init_graph,
    populate_cpts,
    findall(JNode, node_json(JNode), Nodes),
    findall(JArc , arc_json(JArc) , Arcs),
    Dict = _{ nodes:Nodes, arcs:Arcs }.



%%-----------------------------------------------------------------
%% Export reasoning metadata in JSON
%%-----------------------------------------------------------------
%% TODO: Generalize

build_planner_metadata(Dict) :-
    export_facts(Facts),
    export_justifications(Justs),
    Dict = _{ facts:Facts, justifications:Justs }.

export_facts(FactStrings) :-
    findall(String,
        (
            obs(Type, Name, A, B),
            format(atom(String), "obs(~w, ~w, ~w, ~w)", [Type, Name, A, B])
        ),
        FactStrings).

export_justifications(Justifications) :-
    obs(context, self, _, Self),

    findall(Act0,
            ( action(Act0, _, _, _, _),
              Act0 =.. [_Fun, Self | _]
            ),
            RawActs),
    sort(RawActs, Acts),
    findall(J,
      ( member(Act, Acts),
        justify(Act, Label, Pol),

        Act =.. [_Name, Self, Target],
        %Pol == pos,

        clause(justification(Label, Self, Target, Actors), Body),
        call(Body),

        numbervars((Act,Actors,Body), 0,_),
        term_string(Act,    ActStr,    [quoted(true),numbervars(true)]),
        term_string(Actors, ActorsStr, [quoted(true),numbervars(true)]),

        body_to_list(Body, BList),
        maplist(term_to_qstring, BList, BodyStrs),

        J = _{ action : ActStr,
               label  : Label,
               polarity : Pol,
               actors : ActorsStr,
               body   : BodyStrs }
      ),
      Js),

    sort(Js, Justifications).


term_to_qstring(Term, Str) :-
    term_string(Term, Str, [quoted(true),numbervars(true)]).

body_to_list((A,B), [A|R]) :- body_to_list(B, R).
body_to_list(A, [A])      :- A \= (_, _).

dump_json :-
    build_influence_diagram(Diagram),
    build_planner_metadata(Meta),
    Full = _{ diagram:Diagram,
              metadata:Meta },
    json_write_dict(current_output, Full, [indent(2)]),
    nl.



%%-----------------------------------------------------------------
%% Main
%%-----------------------------------------------------------------

main :-
    dump_json.

:- initialization(main, main).




%%-----------------------------------------------------------------
%% Example game facts
%%-----------------------------------------------------------------
% TODO: dicts in Prolog are ordered lexicographically. So, players' names should be defined in alphabetical order.
player(0, alfred).
player(1, arthur).
player(2, tony).
player(3, mario).
player(4, paul).
player(5, ritchie).
player(6, wolfang).
phase(day).
day(2).
self(wolfang).
event(role, wolfang, wolf).
event(role, arthur, wolf).
event(killed, paul).
event(identify_declared(wolf), tony, arthur).
event(accuse, arthur, tony).
event(support, ritchie, tony).
event(identify_declared(seer), tony, tony).
event(identify_declared(seer), arthur, arthur).
event(identify_declared(good), arthur, alfred).
event(support, alfred, arthur).
event(accuse, tony, arthur).
event(accuse, ritchie, tony).
event(support, arthur, ritchie).
















