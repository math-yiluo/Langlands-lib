import Langlands.Geometry.Building.KPMoyPrasadProductCongruenceRangeProof
import Langlands.Geometry.Building.KPMoyPrasadEquivarianceTransport

/-! # Product equivariance in the congruence range over the base field -/

noncomputable section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
set_option quotPrecheck false in
local notation "L" => P.unramifiedApartmentLift.2

private theorem baseChangeAffineHom :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F K))
  infer_instance

set_option allowUnsafeReducibility true in
attribute [local irreducible] GroupScheme.baseChange CommGroupScheme.baseChange

private local instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom :=
  baseChangeAffineHom

set_option maxHeartbeats 1000000 in
/-- Elimination of the existential in the product predicate at a lift. -/
private theorem productHomInLiftElim (x : P.Apartment) {t : P.UnramifiedComparisonTorus}
    (L' : t.ApartmentLift) {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {φ : P.BaseMoyPrasadHom hG hP h x r s} {p : Prop}
    (hφ : P.IsMoyPrasadProductHomInLift hG hP h x L' hr hrs hs φ)
    (k : ∀ (hWeak : IsWeaklyInducedTorus F
        (L'.buildingData.centralizerTorus L'.centralizer_isTorus))
      (φK : L'.buildingData.UnramifiedMoyPrasadHom L'.centralizer_isTorus (L'.e x) r s),
      L'.buildingData.IsMoyPrasadProductHom L'.centralizer_isTorus (L'.e x) hr hrs hs hWeak φK →
      P.IsUnramifiedMoyPrasadCompatible hG hP h x L' (r := r) (s := s) φ φK → p) :
    p :=
  Exists.elim hφ fun hWeak hp => Exists.elim hp fun φK hp => k hWeak φK hp.1 hp.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Equivariance over the base field follows from the commutation of every pair of
product homomorphisms at the lifted points of the chosen lift. -/
theorem moyPrasadEquivariantAt_of_productInLift {θ : G ≅ G} {x x' : P.Apartment}
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hθ : P.AutomorphismMapsLiftedPoint θ x x' L L)
    (hK : ∀ (hWeak hWeak' : IsWeaklyInducedTorus F
        ((L).buildingData.centralizerTorus (L).centralizer_isTorus))
      (φK : (L).buildingData.UnramifiedMoyPrasadHom (L).centralizer_isTorus ((L).e x) r s)
      (φK' : (L).buildingData.UnramifiedMoyPrasadHom (L).centralizer_isTorus ((L).e x') r s),
      (L).buildingData.IsMoyPrasadProductHom (L).centralizer_isTorus ((L).e x) hr hrs hs
        hWeak φK →
      (L).buildingData.IsMoyPrasadProductHom (L).centralizer_isTorus ((L).e x') hr hrs hs
        hWeak' φK' →
      MoyPrasadHom.Commutes
        (rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map θ.hom))
        (GenericLie.map O ((GroupScheme.baseChange (baseMap F K)).map θ.hom)).toAddMonoidHom
        φK φK')
    {φ : P.BaseMoyPrasadHom hG hP h x r s} {φ' : P.BaseMoyPrasadHom hG hP h x' r s}
    (hφ : P.IsBaseMoyPrasadProductHom hG hP h x hr hrs hs φ)
    (hφ' : P.IsBaseMoyPrasadProductHom hG hP h x' hr hrs hs φ') :
    P.MoyPrasadEquivariantAt hG hP h θ x x' r s φ φ' := by
  exact P.productHomInLiftElim hG hP h x L hφ fun hWeak φK hφK hcK =>
    P.productHomInLiftElim hG hP h x' L hφ' fun hWeak' φK' hφK' hcK' =>
      P.moyPrasadEquivariantAt_of_unramified hG hP h hθ hcK hcK'
        (hK hWeak hWeak' φK φK' hφK hφK')

end ParahoricBuildingData

/-- The base-field congruence-range case follows from the unramified congruence-range case
in the chosen apartment lift. -/
theorem UnramifiedMoyPrasadProductCongruenceRangeStatement.base
    (hU : UnramifiedMoyPrasadProductCongruenceRangeStatement.{u}) :
    BaseMoyPrasadProductCongruenceRangeStatement.{u} := by
  intro hLift F _ _ _ _ G _ P hG hP h θ x x' hθ _ r s hr hrs hs hRange φ φ' hφ hφ'
  have hθK := hLift F G P hP θ x x' hθ _ _ P.unramifiedApartmentLift.2
    P.unramifiedApartmentLift.2
  refine P.moyPrasadEquivariantAt_of_productInLift hG hP h hr hrs hs hθK ?_ hφ hφ'
  intro hWeak hWeak' φK φK' hφK hφK'
  exact (hU F _ _ _ _ _ hWeak hWeak' _ _ _ hθK r s hr hrs hs hRange φK φK' hφK hφK').2

/-- In the congruence range the base-field product comparison is equivariant. -/
theorem baseMoyPrasadProductCongruenceRange :
    BaseMoyPrasadProductCongruenceRangeStatement.{u} :=
  UnramifiedMoyPrasadProductCongruenceRangeStatement.base unramifiedMoyPrasadProductCongruenceRange

end Langlands.Geometry.Building
