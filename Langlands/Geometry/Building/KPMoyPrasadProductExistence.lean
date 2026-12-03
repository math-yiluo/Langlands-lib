import Langlands.Geometry.Building.KPMoyPrasadProductEquivariance
import Langlands.Geometry.Building.KPMoyPrasadRestrictionAssembly

/-! # Existence and uniqueness of the specified product Moy–Prasad homomorphism -/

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

/-- The prescribed torus and root homomorphisms determine a unique product homomorphism
over the maximal unramified field, surjective with the depth-`s` group as kernel. -/
def UnramifiedMoyPrasadProductExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)),
    ∃ φ : B.UnramifiedMoyPrasadHom hT x r s,
      B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ ∧ Function.Surjective φ ∧
      φ.ker = (B.minimalCongruentMoyPrasad hT x s).subgroupOf
        (B.minimalCongruentMoyPrasad hT x r) ∧
      ∀ ψ : B.UnramifiedMoyPrasadHom hT x r s,
        B.IsMoyPrasadProductHom hT x hr hrs hs hWeak ψ → ψ = φ

/-- The product homomorphism descends to a surjective homomorphism with the depth-`s`
kernel. Compatibility with the product homomorphism in any special-torus apartment lift
specifies the same base-field map. -/
def BaseMoyPrasadProductExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r),
    HasWeaklyInducedMaximallySplitTorus F G →
    (∀ (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift) (v : ℝ≥0),
      L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v =
        (P.moyPrasadModel hG hP h x v).baseChangeUnramified.lieLattice) ∧
    ∃ φ : P.BaseMoyPrasadHom hG hP h x r s,
      Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf
        (P.minimalCongruentMoyPrasad h x r) ∧
      ∀ (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift),
        P.IsMoyPrasadProductHomInLift hG hP h x L hr hrs hs φ ∧
        ∀ ψ : P.BaseMoyPrasadHom hG hP h x r s,
          P.IsMoyPrasadProductHomInLift hG hP h x L hr hrs hs ψ → ψ = φ

/-- The existence and uniqueness theorem for alternative (1) of KP §13.5, with the
ordered factor, assembly, Lie grading, root comparison and transport inputs explicit. -/
def MoyPrasadProductExistenceStatement : Prop :=
  UnramifiedMoyPrasadOrderedFactorsStatement.{u} →
  UnramifiedMoyPrasadRestrictionAssemblyStatement.{u} →
  UnramifiedMoyPrasadLieGradingStatement.{u} →
  UnramifiedMoyPrasadRootComparisonStatement.{u} →
  UnramifiedMoyPrasadProductExistenceStatement.{u} ∧
    (MoyPrasadUnramifiedLiftTransportStatement.{u} →
      UnramifiedMoyPrasadProductEquivarianceStatement.{u} →
      UnramifiedMoyPrasadProductGaloisStatement.{u} →
      BaseMoyPrasadProductExistenceStatement.{u})

end Langlands.Geometry.Building
