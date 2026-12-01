import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CompactCohomologyBaseChange
import Langlands.Correspondence.Laumon.FourierRankComparisons

/-!
# Constant field extension and the compact-support Euler characteristic of the affine line

Proof of `Langlands.Henniart.Laumon.ConstantExtensionEulerCharacteristicStatement`: for a finite
extension `k₁` of the finite field `k`, pulling a bounded constructible complex `K` on the affine
line `A = 𝔸¹_k` back to `A_{k₁} = 𝔸¹_{k₁}` keeps the compact-support Euler characteristic,
`χ_c(A_{k₁} ⊗ k̄₁, K_{k₁}) = χ_c(A ⊗ k̄, K)`. The square formed by `A_{k₁} ⟶ A` over
`Spec k₁ ⟶ Spec k` is cartesian (`AffineSpace.isPullback_map`), so this is the case `X = A` of
`compactEulerCharacteristic_schemeUpperStar`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **A finite extension of the constant field keeps the compact-support Euler characteristic on
the affine line** (Laumon 1987, proof of (2.3.1.1), p. 158):
`χ_c(A_{k₁}, K_{k₁}) = χ_c(A, K)`. -/
theorem constantExtensionEulerCharacteristic :
    ConstantExtensionEulerCharacteristicStatement.{u} := by
  intro k _ _ k₁ _ _ _ ℓ _ _ _ K
  exact compactEulerCharacteristic_schemeUpperStar k k₁ ℓ (fourierLineBaseChange k k₁)
    (AffineSpace.isPullback_map _) K

end Langlands.Henniart.Laumon
