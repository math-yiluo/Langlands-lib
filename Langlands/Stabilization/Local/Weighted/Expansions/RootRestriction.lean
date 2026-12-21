import Langlands.Stabilization.Local.Weighted.Expansions.Lattice
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis

/-! # The closed root subsystem attached to a lattice class -/

open Classical Langlands.GMFamily

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- The root-system part of the construction of `G_J` in II.3.1, in Euclidean
coordinates for the ambient roots and integral coordinates on the split centre. -/
def RootRestrictionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (I : Type) [Fintype I] (χ : a → I → ℤ) (e : (I → ℝ) ≃ₗ[ℝ] a),
      let res := χ ∘ restrictedRoot a
      let S := ((restrictedRoots a R).erase 0).image χ
      let n := Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)
      (∀ r ∈ R, e (fun i => (res r i : ℝ)) = restrictedRoot a r) →
      ∀ J : Submodule ℤ (I → ℤ),
        let Q := absoluteRootsIn R res J
        Q ⊆ R ∧ IsRootSet Q ∧
        (∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ R → x + y ∈ Q) ∧
        (∀ r ∈ R, restrictedRoot a r = 0 → r ∈ Q) ∧ IsLeviSpace Q a ∧
        ((restrictedRoots a Q).erase 0).image χ = rootsIn S J ∧
        (∀ w : E → E, R.image w = R →
          (∀ r ∈ R, restrictedRoot a (w r) = restrictedRoot a r) → Q.image w = Q) ∧
        (J ∈ classes S n → centralSpace Q = centralSpace R)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RootRestrictionStatement
