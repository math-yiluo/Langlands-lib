import Langlands.Geometry.Building.TorusFiltration.MoyPrasad
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasad

/-! # Agreement of the two minimal congruent torus comparisons -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

/-- The agreement assertion of KP Proposition B.10.16. For a weakly induced
`K`-torus and depths `1 ≤ r ≤ s ≤ r + ⌊r⌋`, the integer-shift homomorphism equals
the underlying homomorphism of the weakly induced comparison on the minimal
congruent point and Lie quotients. -/
def MinimalCongruentMoyPrasadAgreementStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) (hWeak : IsWeaklyInducedTorus F T)
    (h𝔩 : IntegralModel.CongruenceModelLieLatticeStatement.{u})
    (hF : IntegralModel.CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊),
    let hs₂ : s ≤ 2 * r := by
      rw [two_mul]
      exact hs.trans (add_le_add le_rfl (Nat.floor_le zero_le))
    minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs =
      (minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s
        (zero_lt_one.trans_le hr) hrs hs₂ hWeak).toMonoidHom

end Langlands.Geometry.Building
