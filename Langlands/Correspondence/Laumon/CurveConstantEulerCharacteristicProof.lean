import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.CurveConstantCohomology

/-!
# Proof of `CurveConstantEulerCharacteristicStatement`

The theorem `curveConstantEulerCharacteristic` proves
`Langlands.Henniart.Laumon.CurveConstantEulerCharacteristicStatement` from the degree-wise
dimensions of `Langlands.Correspondence.Laumon.CurveConstantCohomology`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Euler characteristic of a curve with constant coefficients** (Raynaud 1965, p. 129,
used in the proof of Lemme 1, pp. 133–134; the `ℓ`-adic cohomology of the constant sheaf,
p. 136). For a smooth proper geometrically connected curve `X` of genus `g` over a finite field
`k`, the cohomology of `X_k̄` with coefficients in a finite field `Λ` of characteristic different
from that of `k`, and with `ℓ`-adic coefficients for a prime `ℓ ≠ char k`, has dimensions
`1, 2g, 1` in degrees `0, 1, 2` and vanishes in other degrees, so its Euler characteristic is
`2 - 2g`. -/
theorem curveConstantEulerCharacteristic : CurveConstantEulerCharacteristicStatement.{u} := by
  intro k _ _ X _ _ _
  refine ⟨fun Λ _ _ hΛ ↦ ?_, fun ℓ _ _ ↦ ?_⟩
  · have h := support_finite_and_alternatingSum_eq_two_sub_two_mul
      (b := fun i : ℤ ↦ Module.finrank Λ
        (torsionCompactCohomology Λ X.hom (constantTorsionSheaf Λ X.left) i)) X.hom.genus
      (finrank_torsionCompactCohomology_constant_zero X.hom Λ hΛ)
      (finrank_torsionCompactCohomology_constant_one X.hom Λ hΛ)
      (finrank_torsionCompactCohomology_constant_two X.hom Λ hΛ)
      (fun _ h0 h1 h2 ↦ finrank_torsionCompactCohomology_constant_eq_zero X.hom Λ hΛ h0 h1 h2)
    exact ⟨finiteDimensional_torsionCompactCohomology_constant X.hom Λ hΛ, h.1, h.2⟩
  · exact support_finite_and_alternatingSum_eq_two_sub_two_mul
      (b := fun n : ℤ ↦ compactCohomologyDimension k ℓ X
        (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) n) X.hom.genus
      (compactCohomologyDimension_unit_zero k ℓ X)
      (compactCohomologyDimension_unit_one k ℓ X)
      (compactCohomologyDimension_unit_two k ℓ X)
      (fun _ h0 h1 h2 ↦ compactCohomologyDimension_unit_eq_zero k ℓ X h0 h1 h2)

end Langlands.Henniart.Laumon
