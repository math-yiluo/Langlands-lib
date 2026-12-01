import Langlands.Geometry.Building.KPMinimalCongruentRationalFamily

/-! # The double-root condition for `Z(F)_r` (KP §9.8)

The subgroups `Z(F)_r` built from the minimal congruent torus filtration satisfy the sharper
positive-depth bound for pairs involving a double root: they are the centralizer filtration of
the rational Moy–Prasad family `G(F) ∩ G(K)ᵐᶜ_{x,r}` of a special-torus lift of the building
of `G`.
-/

universe u

namespace Langlands.Geometry.Building

/-- **Double-root condition** (KP §9.8): the subgroups `Z(F)_r` satisfy the sharper
positive-depth bound for pairs involving a double root, since they are the centralizer
filtration of the minimal congruent rational Moy–Prasad family. -/
theorem minimalCongruentCentralizerDoubleRoot :
    MinimalCongruentCentralizerDoubleRootStatement.{u} := by
  intro F _ _ _ _ G _ P hP h
  obtain ⟨Q, hQ, x₀, hx₀⟩ := P.exists_rationalMoyPrasadFamily_minimalCongruent hP h
  rw [← hx₀]
  exact hQ.isDoubleRootCommutatorFriendly hP x₀

end Langlands.Geometry.Building
