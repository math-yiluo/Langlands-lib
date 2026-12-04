import Langlands.Geometry.Building.KPMoyPrasadProductHom
import Langlands.Geometry.Building.TorusFiltration.TorusMoyPrasadAgreement
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof

/-! # Agreement of the two torus comparisons in the integer-shift range -/

noncomputable section


universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffine T.X.left]

/-- In the range of the integer-shift construction the weakly induced torus
comparison and the congruence comparison have equal values on depth points. -/
theorem moyPrasadWeaklyInducedTorusHom_eq_integerShift
    (hT : IsTorus T.toGrp) {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F T) (hr₁ : 1 ≤ r) (hs₁ : s ≤ r + ⌊r⌋₊) :
    moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak =
      minimalCongruentMoyPrasadHom F T hT congruenceModelLieLattice r s hr₁ hs₁ := by
  have h := minimalCongruentMoyPrasad_eq_ofWeaklyInduced F T hT hWeak congruenceModelLieLattice
    congruenceLieFunctoriality r s hr₁ hrs hs₁ hs
  apply MonoidHom.ext
  intro g
  have hg := DFunLike.congr_fun h (QuotientGroup.mk g)
  rw [minimalCongruentMoyPrasad_mk] at hg
  exact hg.symm

set_option maxHeartbeats 400000 in
/-- If the weakly induced torus comparison equals the integer-shift homomorphism, its value
on a depth point is the class of the congruence–Lie value of the point in the base model. -/
theorem moyPrasadWeaklyInducedTorusHom_eq_mk
    (hT : IsTorus T.toGrp) {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F T) (hr₁ : 1 ≤ r) (hs₁ : s ≤ r + ⌊r⌋₊)
    (he : moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak =
      minimalCongruentMoyPrasadHom F T hT congruenceModelLieLattice r s hr₁ hs₁)
    (g : minimalCongruentPoints F T hT r)
    (Z : (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.lieLatticeAt
      (torusMoyPrasadLevel r hr₁))
    (hnn : torusMoyPrasadLevel r hr₁ ≤ 2 * torusMoyPrasadLevel r hr₁)
    (hmm : ((2 * torusMoyPrasadLevel r hr₁ : ℕ+) : ℕ) ≤ 2 * (torusMoyPrasadLevel r hr₁ : ℕ))
    (hZ : (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.congruenceLieHom
      (minimalCongruentModel F T hT (torusMoyPrasadBase r)).property.1 hnn hmm
      (MulEquiv.subgroupCongr (congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr₁).symm g) =
        Multiplicative.ofAdd (Submodule.Quotient.mk Z))
    (hZr : Z.val ∈ minimalCongruentLie F T hT r) :
    moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak g =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨Z.val, hZr⟩) := by
  have h1 : moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak g =
      minimalCongruentMoyPrasadHom F T hT congruenceModelLieLattice r s hr₁ hs₁ g :=
    DFunLike.congr_fun he g
  rw [h1, minimalCongruentMoyPrasadHom_apply, hZ]
  rfl

end Langlands.Geometry.Building
