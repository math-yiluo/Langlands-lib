import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom
import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.GroupScheme.IntegralModel.LieLatticeBaseChange

/-! # Existence and uniqueness of the congruence comparison -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment)

private instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- The type of a Moy–Prasad homomorphism over the base field. -/
abbrev BaseMoyPrasadHom (r s : ℝ≥0) :=
  MoyPrasadHom (P.minimalCongruentMoyPrasad h x r)
    (P.moyPrasadLie hG hP h x r).toAddSubgroup (P.moyPrasadLie hG hP h x s).toAddSubgroup

/-- Compatibility of a base-field homomorphism with a homomorphism in a given apartment
lift. Scalar extension must take the depth groups and lattices into their counterparts at
every depth. The last condition is the square on representatives. -/
def IsUnramifiedMoyPrasadCompatible
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) {r s : ℝ≥0}
    (φ : P.BaseMoyPrasadHom hG hP h x r s)
    (φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s) : Prop :=
  let f := rationalExtend F (inertiaFixedField F) G
  let d := GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G
  (∀ v : ℝ≥0, ∀ g ∈ P.minimalCongruentMoyPrasad h x v,
    f g ∈ L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) v) ∧
  (∀ v : ℝ≥0, ∀ X ∈ P.moyPrasadLie hG hP h x v,
    d X ∈ L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v) ∧
  MoyPrasadHom.Commutes f d φ φK

/-- Compatibility with the specified congruence homomorphism in an unramified apartment lift. -/
def IsMoyPrasadCongruenceHomInLift
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) {r s : ℝ≥0}
    (φ : P.BaseMoyPrasadHom hG hP h x r s) : Prop :=
  ∃ φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s,
    L.buildingData.IsMoyPrasadCongruenceHom L.centralizer_isTorus (L.e x)
      (r := r) (s := s) φK ∧
      P.IsUnramifiedMoyPrasadCompatible hG hP h x (t := t) L (r := r) (s := s) φ φK

/-- The homomorphism over the base field is compatible with the specified congruence
homomorphism in the chosen unramified apartment lift. -/
def IsBaseMoyPrasadCongruenceHom {r s : ℝ≥0}
    (φ : P.BaseMoyPrasadHom hG hP h x r s) : Prop :=
  P.IsMoyPrasadCongruenceHomInLift hG hP h x (t := P.unramifiedApartmentLift.1)
    P.unramifiedApartmentLift.2 (r := r) (s := s) φ

end ParahoricBuildingData

/-- Over the maximal unramified field, every pair of smooth models at the prescribed
starting depths gives admissible data, and the resulting homomorphism is unique,
surjective and has the depth-`s` group as kernel. -/
def UnramifiedMoyPrasadCongruenceExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (r s : ℝ≥0), r ≤ s → MoyPrasadCongruenceRange r s →
    (∀ (r₀ : ℝ≥0) (n : ℕ+), r₀ < 1 → r = r₀ + (n : ℕ) → s ≤ r₀ + 2 * (n : ℕ) →
      ∀ (N : B.MoyPrasadDepthModel hT x r₀)
        (M : B.MoyPrasadDepthModel hT x (s - (n : ℕ))),
        ∃ D : B.MoyPrasadCongruenceData hT x r s,
          D.r₀ = r₀ ∧ D.n = n ∧ D.source.model = N.model ∧ D.denominator.model = M.model) ∧
    ∃ φ : B.UnramifiedMoyPrasadHom hT x r s,
      B.IsMoyPrasadCongruenceHom hT x φ ∧ Function.Surjective φ ∧
      φ.ker = (B.minimalCongruentMoyPrasad hT x s).subgroupOf
        (B.minimalCongruentMoyPrasad hT x r) ∧
      ∀ ψ : B.UnramifiedMoyPrasadHom hT x r s, B.IsMoyPrasadCongruenceHom hT x ψ → ψ = φ

/-- The two-model comparison descends uniquely to the base field, with the same
surjectivity and kernel properties. The upstairs lattices agree with those of the
base-changed models in `MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement`. -/
def BaseMoyPrasadCongruenceExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (r s : ℝ≥0), r ≤ s → MoyPrasadCongruenceRange r s →
    (let L := P.unramifiedApartmentLift.2
     ∀ v : ℝ≥0, L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v =
       (P.moyPrasadModel hG hP h x v).baseChangeUnramified.lieLattice) ∧
    ∃ φ : P.BaseMoyPrasadHom hG hP h x r s,
      P.IsBaseMoyPrasadCongruenceHom hG hP h x φ ∧ Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf
        (P.minimalCongruentMoyPrasad h x r) ∧
      ∀ ψ : P.BaseMoyPrasadHom hG hP h x r s, P.IsBaseMoyPrasadCongruenceHom hG hP h x ψ →
        ψ = φ

/-- Existence and uniqueness of the specified comparison in alternative (2) over
the maximal unramified field and over the base field. -/
def MoyPrasadCongruenceExistenceStatement : Prop :=
  UnramifiedMoyPrasadCongruenceExistenceStatement.{u} ∧ BaseMoyPrasadCongruenceExistenceStatement.{u}

end Langlands.Geometry.Building
