import Langlands.Geometry.Building.KPMoyPrasadProductHom
import Langlands.Geometry.Building.KPMoyPrasadCongruenceEquivariance

/-! # Equivariance of the specified product Moy–Prasad homomorphism -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- In the weakly induced range, the product comparison over the maximal unramified
field commutes with automorphisms transporting the apartment points. -/
def UnramifiedMoyPrasadProductEquivarianceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B B' : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT'))
    (θ : H ≅ H) (x : B.Apartment) (x' : B'.Apartment),
    B.AutomorphismMapsPoint B' θ x x' →
    ∀ (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
      (φ : B.UnramifiedMoyPrasadHom hT x r s) (φ' : B'.UnramifiedMoyPrasadHom hT' x' r s),
      B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ →
      B'.IsMoyPrasadProductHom hT' x' hr hrs hs hWeak' φ' →
      let f := rationalPoints.map θ.hom
      let d := GenericLie.map (fixedFieldIntegers F) θ.hom
      (∀ v : ℝ≥0, v = r ∨ v = s →
        (B.minimalCongruentMoyPrasad hT x v).map f = B'.minimalCongruentMoyPrasad hT' x' v ∧
        (B.moyPrasadDepthLie hT x v).map d = B'.moyPrasadDepthLie hT' x' v) ∧
      MoyPrasadHom.Commutes f d.toAddMonoidHom φ φ'

/-- Coefficient equivariance of the specified product homomorphism at a lifted point. -/
def UnramifiedMoyPrasadProductGaloisStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift)
    (x : P.Apartment) (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus))
    (φ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s),
    L.buildingData.IsMoyPrasadProductHom L.centralizer_isTorus (L.e x) hr hrs hs hWeak φ →
    let J := L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x)
    let V := L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x)
    ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (g : J r) (X : (V r).toAddSubgroup),
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
      ∃ (hg : rationalConjugate F (inertiaFixedField F) G σ g ∈ J r)
        (hX : genericLieGaloisConjugate G σ X ∈ V r),
        φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)

/-- The weakly induced case of KP Theorem 13.5.1 (2), given the transport of
rational automorphisms to the lifted apartment points. -/
def BaseMoyPrasadProductEquivarianceStatement : Prop :=
  MoyPrasadUnramifiedLiftTransportStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (θ : G ≅ G) (x x' : P.Apartment), P.AutomorphismMapsPoint θ x x' →
    HasWeaklyInducedMaximallySplitTorus F G →
    ∀ (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
      (φ : P.BaseMoyPrasadHom hG hP h x r s) (φ' : P.BaseMoyPrasadHom hG hP h x' r s),
      P.IsBaseMoyPrasadProductHom hG hP h x hr hrs hs φ →
      P.IsBaseMoyPrasadProductHom hG hP h x' hr hrs hs φ' →
      P.MoyPrasadEquivariantAt hG hP h θ x x' r s φ φ'

/-- Automorphism and coefficient equivariance for the product comparison in alternative (1). -/
def MoyPrasadProductEquivarianceStatement : Prop :=
  UnramifiedMoyPrasadProductEquivarianceStatement.{u} ∧
    UnramifiedMoyPrasadProductGaloisStatement.{u} ∧
    BaseMoyPrasadProductEquivarianceStatement.{u}

end Langlands.Geometry.Building
