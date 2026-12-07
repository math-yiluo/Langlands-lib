import Langlands.Representation.Category.Subquotients
import Mathlib.Basic.Complex.Basic

/-! # Composition of embeddings of smooth representations -/

namespace Langlands.SmoothRep

open _root_.CategoryTheory

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- Being a subrepresentation up to isomorphism is transitive. -/
theorem IsSubrepresentation.trans {A B C : SmoothRep.{0, uG, uV} ℂ G}
    (h₁ : IsSubrepresentation A B) (h₂ : IsSubrepresentation B C) : IsSubrepresentation A C := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨f ≫ g, ?_⟩
  rw [hom_comp]
  exact hg.comp hf

end Langlands.SmoothRep
