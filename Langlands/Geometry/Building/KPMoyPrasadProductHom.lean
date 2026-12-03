import Langlands.Geometry.Building.KPMoyPrasadCongruenceExistence
import Langlands.Geometry.Building.KPMoyPrasadRootComparison
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasad

/-! # The specified Moy–Prasad homomorphism in the weakly induced range -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- The weakly induced torus comparison of Proposition B.6.9 on depth-`r` representatives. -/
def moyPrasadWeaklyInducedTorusHom (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffine T.X.left] (hT : IsTorus T.toGrp) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) (hWeak : IsWeaklyInducedTorus F T) :
    MoyPrasadHom (minimalCongruentPoints F T hT r)
      (minimalCongruentLie F T hT r).toAddSubgroup
      (minimalCongruentLie F T hT s).toAddSubgroup :=
  (minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak).toMonoidHom.comp
    (QuotientGroup.mk' _)

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

local notation "O" => fixedFieldIntegers F
local notation "T" => B.centralizerTorus hT

/-- A product homomorphism has the weakly induced torus comparison and the specified
indivisible root-block comparisons as its restrictions, via the respective inclusions. -/
def IsMoyPrasadProductHom (x : B.Apartment) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) (hWeak : IsWeaklyInducedTorus F T)
    (φ : B.UnramifiedMoyPrasadHom hT x r s) : Prop :=
  MoyPrasadHom.Commutes (rationalPoints.map B.centralizer.j)
    (GenericLie.map O B.centralizer.j).toAddMonoidHom
    (moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak) φ ∧
  ∀ a : B.IndivisibleRoot, ∃ ρ : B.MoyPrasadRootHom hT x a r s,
    B.IsMoyPrasadRootHom hT x a ρ ∧
      MoyPrasadHom.Commutes (MonoidHom.id (rationalPoints H)) (AddMonoidHom.id (GenericLie O H)) ρ φ

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

private instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- A homomorphism over the base field compatible with the specified product comparison
in a given apartment lift. -/
def IsMoyPrasadProductHomInLift {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (φ : P.BaseMoyPrasadHom hG hP h x r s) : Prop :=
  ∃ hWeak : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus),
    ∃ φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s,
      L.buildingData.IsMoyPrasadProductHom L.centralizer_isTorus (L.e x) hr hrs hs hWeak φK ∧
        P.IsUnramifiedMoyPrasadCompatible hG hP h x (t := t) L (r := r) (s := s) φ φK

/-- The product homomorphism over the base field, specified by compatibility in the
chosen unramified apartment lift. -/
def IsBaseMoyPrasadProductHom {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (φ : P.BaseMoyPrasadHom hG hP h x r s) : Prop :=
  P.IsMoyPrasadProductHomInLift hG hP h x (t := P.unramifiedApartmentLift.1)
    P.unramifiedApartmentLift.2 hr hrs hs φ

end ParahoricBuildingData

end Langlands.Geometry.Building
