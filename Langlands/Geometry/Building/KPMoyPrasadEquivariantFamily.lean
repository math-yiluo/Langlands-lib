import Langlands.Geometry.Building.KPMoyPrasadProductExistence

/-! # The automorphism-equivariant family of Moy–Prasad isomorphisms -/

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

/-- A comparison over the maximal unramified field induces an isomorphism on the
depth quotients if it surjects onto the Lie quotient and has the depth-`s` kernel. -/
def MaximalUnramified.BuildingData.IsMoyPrasadQuotientHom
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (r s : ℝ≥0) (φ : B.UnramifiedMoyPrasadHom hT x r s) : Prop :=
  Function.Surjective φ ∧
    φ.ker = (B.minimalCongruentMoyPrasad hT x s).subgroupOf (B.minimalCongruentMoyPrasad hT x r)

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)

/-- A comparison in an apartment lift with the required lattices, surjectivity,
kernel and scalar extension square. -/
structure UnramifiedMoyPrasadComparison (x : P.Apartment)
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) {r s : ℝ≥0}
    (φ : P.BaseMoyPrasadHom hG hP h x r s) where
  lieLattices_eq (v : ℝ≥0) : L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v =
    (P.moyPrasadModel hG hP h x v).baseChangeUnramified.lieLattice
  hom : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s
  isQuotientHom : L.buildingData.IsMoyPrasadQuotientHom L.centralizer_isTorus (L.e x) r s hom
  isCompatible : P.IsUnramifiedMoyPrasadCompatible hG hP h x (t := t) L (r := r) (s := s) φ hom

/-- In the given apartment lift, the Lie lattices come from the base-changed models
and there is a compatible comparison which is surjective with the depth-`s` kernel. -/
def HasUnramifiedMoyPrasadComparison (x : P.Apartment)
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) {r s : ℝ≥0}
    (φ : P.BaseMoyPrasadHom hG hP h x r s) : Prop :=
  Nonempty (P.UnramifiedMoyPrasadComparison hG hP h x L φ)

end ParahoricBuildingData

/-- KP Theorem 13.5.1 (2), given existence and equivariance for the two specified
constructions. Under alternative (1) or (2) there is one family of maps compatible with
scalar extension and equivariant for every rational automorphism transporting the points. -/
def MoyPrasadEquivariantFamilyStatement : Prop :=
  MoyPrasadCongruenceExistenceStatement.{u} →
  MoyPrasadCongruenceEquivarianceStatement.{u} →
  UnramifiedMoyPrasadProductExistenceStatement.{u} →
  BaseMoyPrasadProductExistenceStatement.{u} →
  BaseMoyPrasadProductEquivarianceStatement.{u} →
  MoyPrasadUnramifiedLiftTransportStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (r s : ℝ≥0), 0 < r → r ≤ s →
    ((HasWeaklyInducedMaximallySplitTorus F G ∧ s ≤ 2 * r) ∨ MoyPrasadCongruenceRange r s) →
    ∃ φ : ∀ x : P.Apartment, P.BaseMoyPrasadHom hG hP h x r s,
      (∀ x : P.Apartment,
        Function.Surjective (φ x) ∧
        (φ x).ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf
          (P.minimalCongruentMoyPrasad h x r) ∧
        P.HasUnramifiedMoyPrasadComparison hG hP h x (t := P.unramifiedApartmentLift.1)
          P.unramifiedApartmentLift.2 (r := r) (s := s) (φ x)) ∧
      ∀ (θ : G ≅ G) (x x' : P.Apartment), P.AutomorphismMapsPoint θ x x' →
        P.MoyPrasadEquivariantAt hG hP h θ x x' r s (φ x) (φ x')

end Langlands.Geometry.Building
