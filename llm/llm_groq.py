from .llm_interface import LLMInterface
import os
from groq import Groq
from dotenv import load_dotenv

load_dotenv()

class GroqLLM(LLMInterface):
    def __init__(self, model="llama-3.3-70b-versatile"):
        self.model = model
        api_key = os.getenv("GROQ_API_KEY")
        if not api_key:
            raise RuntimeError("GROQ_API_KEY not found in environment variables.")
        self.client = Groq(api_key=api_key)

    def generate(self, system: str, prompt: str) -> str:
        response = self.client.chat.completions.create(
            model=self.model,
            messages=[
                {"role": "system", "content": system},
                {"role": "user", "content": prompt}
            ]
        )
        return response.choices[0].message.content.strip()