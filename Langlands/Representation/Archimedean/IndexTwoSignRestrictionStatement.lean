import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.IndexNormal

/-! # Irreducible restriction and the sign twist -/

open scoped InnerProductSpace

namespace Langlands.Archimedean

universe u v

/-- An irreducible unitary action stays irreducible on the kernel of a sign
character exactly when twisting by the sign changes its equivalence class. -/
def IndexTwoSignRestrictionStatement : Prop :=
  ∀ {D : Type u} [Group D] {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (χ : D →* ℂˣ), χ.ker.index = 2 →
    ∀ R : D →* (V →L[ℂ] V), IsTopologicallyIrreducible R →
      (∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ) →
      (IsTopologicallyIrreducible (R.comp χ.ker.subtype) ↔
        ¬ ∃ e : V ≃L[ℂ] V, ∀ g x, e (R g x) = (χ g : ℂ) • R g (e x))

end Langlands.Archimedean
