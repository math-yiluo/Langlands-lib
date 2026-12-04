import Langlands.Geometry.Building.KPMoyPrasadProductEquivariance
import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom

/-! # Two cases of the equivariance of the specified product Moy–Prasad homomorphism

This file states the automorphism clause of `MoyPrasadProductEquivarianceStatement` over the
maximal unramified extension when the automorphism carries the maximal split torus of the
first building datum to that of the second, and the automorphism clauses over the maximal
unramified extension and over the base field in the depth range `MoyPrasadCongruenceRange`
of alternative (2) of Kaletha–Prasad §13.5. Each statement adds one hypothesis to the clause
it restricts; the theorems at the end derive it from that clause by instantiation. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- `UnramifiedMoyPrasadProductEquivarianceStatement` for automorphisms `θ` carrying the
maximal split torus of `B` to that of `B'`: some isomorphism `e` of the split tori satisfies
`θ ∘ B.i = B'.i ∘ e`. -/
def UnramifiedMoyPrasadProductMatchedTorusStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B B' : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT'))
    (θ : H ≅ H) (x : B.Apartment) (x' : B'.Apartment),
    (∃ e : B.S ≅ B'.S, B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i) →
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

/-- `UnramifiedMoyPrasadProductEquivarianceStatement` for depths `r, s` in the range
`MoyPrasadCongruenceRange r s` of alternative (2). -/
def UnramifiedMoyPrasadProductCongruenceRangeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B B' : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT'))
    (θ : H ≅ H) (x : B.Apartment) (x' : B'.Apartment),
    B.AutomorphismMapsPoint B' θ x x' →
    ∀ (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r),
      MoyPrasadCongruenceRange r s →
    ∀ (φ : B.UnramifiedMoyPrasadHom hT x r s) (φ' : B'.UnramifiedMoyPrasadHom hT' x' r s),
      B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ →
      B'.IsMoyPrasadProductHom hT' x' hr hrs hs hWeak' φ' →
      let f := rationalPoints.map θ.hom
      let d := GenericLie.map (fixedFieldIntegers F) θ.hom
      (∀ v : ℝ≥0, v = r ∨ v = s →
        (B.minimalCongruentMoyPrasad hT x v).map f = B'.minimalCongruentMoyPrasad hT' x' v ∧
        (B.moyPrasadDepthLie hT x v).map d = B'.moyPrasadDepthLie hT' x' v) ∧
      MoyPrasadHom.Commutes f d.toAddMonoidHom φ φ'

/-- `BaseMoyPrasadProductEquivarianceStatement` for depths `r, s` in the range
`MoyPrasadCongruenceRange r s` of alternative (2). -/
def BaseMoyPrasadProductCongruenceRangeStatement : Prop :=
  MoyPrasadUnramifiedLiftTransportStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (θ : G ≅ G) (x x' : P.Apartment), P.AutomorphismMapsPoint θ x x' →
    HasWeaklyInducedMaximallySplitTorus F G →
    ∀ (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r),
      MoyPrasadCongruenceRange r s →
    ∀ (φ : P.BaseMoyPrasadHom hG hP h x r s) (φ' : P.BaseMoyPrasadHom hG hP h x' r s),
      P.IsBaseMoyPrasadProductHom hG hP h x hr hrs hs φ →
      P.IsBaseMoyPrasadProductHom hG hP h x' hr hrs hs φ' →
      P.MoyPrasadEquivariantAt hG hP h θ x x' r s φ φ'

/-- The matched-torus case and the two congruence-range cases of the automorphism clauses
of `MoyPrasadProductEquivarianceStatement`. -/
def MoyPrasadProductEquivarianceCasesStatement : Prop :=
  UnramifiedMoyPrasadProductMatchedTorusStatement.{u} ∧
    UnramifiedMoyPrasadProductCongruenceRangeStatement.{u} ∧
    BaseMoyPrasadProductCongruenceRangeStatement.{u}

/-- The matched-torus case is an instance of the unramified automorphism clause. -/
theorem UnramifiedMoyPrasadProductEquivarianceStatement.matchedTorus
    (hgen : UnramifiedMoyPrasadProductEquivarianceStatement.{u}) :
    UnramifiedMoyPrasadProductMatchedTorusStatement.{u} := by
  intro F _ _ _ _ H _ B B' hT hT' hWeak hWeak' θ x x' _ hθ r s hr hrs hs φ φ' hφ hφ'
  exact hgen F H B B' hT hT' hWeak hWeak' θ x x' hθ r s hr hrs hs φ φ' hφ hφ'

/-- The unramified congruence-range case is an instance of the unramified automorphism
clause. -/
theorem UnramifiedMoyPrasadProductEquivarianceStatement.congruenceRange
    (hgen : UnramifiedMoyPrasadProductEquivarianceStatement.{u}) :
    UnramifiedMoyPrasadProductCongruenceRangeStatement.{u} := by
  intro F _ _ _ _ H _ B B' hT hT' hWeak hWeak' θ x x' hθ r s hr hrs hs _ φ φ' hφ hφ'
  exact hgen F H B B' hT hT' hWeak hWeak' θ x x' hθ r s hr hrs hs φ φ' hφ hφ'

/-- The base-field congruence-range case is an instance of the base-field clause. -/
theorem BaseMoyPrasadProductEquivarianceStatement.congruenceRange
    (hgen : BaseMoyPrasadProductEquivarianceStatement.{u}) :
    BaseMoyPrasadProductCongruenceRangeStatement.{u} := by
  intro hL F _ _ _ _ G _ P hG hP h θ x x' hθ hW r s hr hrs hs _ φ φ' hφ hφ'
  exact hgen hL F G P hG hP h θ x x' hθ hW r s hr hrs hs φ φ' hφ hφ'

/-- The three cases follow from the automorphism clauses of
`MoyPrasadProductEquivarianceStatement`. -/
theorem MoyPrasadProductEquivarianceStatement.cases
    (hgen : MoyPrasadProductEquivarianceStatement.{u}) :
    MoyPrasadProductEquivarianceCasesStatement.{u} :=
  ⟨hgen.1.matchedTorus, hgen.1.congruenceRange, hgen.2.2.congruenceRange⟩

end Langlands.Geometry.Building
