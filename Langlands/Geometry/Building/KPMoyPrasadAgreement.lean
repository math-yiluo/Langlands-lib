import Langlands.Geometry.Building.KPMoyPrasadProductHom
import Langlands.Geometry.Building.TorusFiltration.TorusMoyPrasadAgreementStatement

/-! # Agreement of the two specified Moy–Prasad homomorphisms -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- Agreement over the maximal unramified field on the intersection of alternatives
(1) and (2) of KP §13.5. -/
def UnramifiedMoyPrasadAgreementStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)),
    MoyPrasadCongruenceRange r s →
    ∀ (φ₁ φ₂ : B.UnramifiedMoyPrasadHom hT x r s),
      B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ₁ →
      B.IsMoyPrasadCongruenceHom hT x φ₂ →
      φ₁ = φ₂

/-- Agreement over the base field of the maps compatible with the specified
comparisons in the common unramified apartment lift. -/
def BaseMoyPrasadAgreementStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r),
    HasWeaklyInducedMaximallySplitTorus F G →
    MoyPrasadCongruenceRange r s →
    ∀ (φ₁ φ₂ : P.BaseMoyPrasadHom hG hP h x r s),
      P.IsBaseMoyPrasadProductHom hG hP h x hr hrs hs φ₁ →
      P.IsBaseMoyPrasadCongruenceHom hG hP h x φ₂ →
      φ₁ = φ₂

/-- KP Theorem 13.5.1 (3), with agreement of the two torus comparisons as an
explicit input. -/
def MoyPrasadAgreementStatement : Prop :=
  MinimalCongruentMoyPrasadAgreementStatement.{u} →
  UnramifiedMoyPrasadAgreementStatement.{u} ∧ BaseMoyPrasadAgreementStatement.{u}

end Langlands.Geometry.Building
