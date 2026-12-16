import Langlands.Ngo.Nonstandard.ProPIsogeny
import Langlands.Ngo.Nonstandard.TorusRealization

/-! # Haar measures for paired tori over a nonarchimedean local field -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Nonstandard

universe u

/-- The integral models needed for the compact open argument exist without a good
reduction assumption on the torus. -/
def TorusIntegralModelStatement (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F))) : Prop :=
  IsTorus T.toGrp → Nonempty (IntegralModel ↥𝒪[F] F T.toGrp)

/-- Borel measures on the rational points of a commutative affine group scheme. -/
abbrev pointMeasure {F : Type u} [Field F] [TopologicalSpace F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  Measure (rationalPoints T.toGrp)

/-- Haar measures compatible via some prime-to-residue-characteristic representative
of the rational isogeny on characters. -/
def PairedHaar {A B : BasedDatum} (ψ : Isogeny A B) {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (mu : pointMeasure T) (nu : pointMeasure U) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  letI : MeasurableSpace (rationalPoints U.toGrp) := borel (rationalPoints U.toGrp)
  ∃ (n : ℕ) (f : T ⟶ U), (ringChar 𝓀[F]).Coprime n ∧ RepresentsMultiple e d ψ.pull n f ∧
    MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom f)) mu nu

/-- Either Haar measure determines its partner. Every representative with prime-to-p
multiplier gives this same comparison. -/
def TorusHaarStatement {A B : BasedDatum} (ψ : Isogeny A B) {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  letI : MeasurableSpace (rationalPoints U.toGrp) := borel (rationalPoints U.toGrp)
  IsTorus T.toGrp → IsTorus U.toGrp → GoodPrime ψ (ringChar 𝓀[F]) → CompatibleTori ψ e d →
  (∀ mu : pointMeasure T, mu.IsHaarMeasure → ∃! nu : pointMeasure U, PairedHaar ψ e d mu nu) ∧
  (∀ nu : pointMeasure U, nu.IsHaarMeasure → ∃! mu : pointMeasure T, PairedHaar ψ e d mu nu) ∧
  ∀ (n : ℕ) (f : T ⟶ U), (ringChar 𝓀[F]).Coprime n → RepresentsMultiple e d ψ.pull n f →
  ∀ (mu : pointMeasure T) (nu : pointMeasure U),
    PairedHaar ψ e d mu nu ↔ MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom f)) mu nu

/-- Compatible changes of integral character coordinates leave matching unchanged. -/
def PairedHaarCoordinatesStatement {A B : BasedDatum} (ψ : Isogeny A B) {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e e' : A.X ≃ₗ[ℤ] geometricCharacters T) (d d' : B.X ≃ₗ[ℤ] geometricCharacters U) : Prop :=
  CompatibleSquare ψ ψ (e.trans e'.symm).toLinearMap (d.trans d'.symm).toLinearMap →
  ∀ (mu : pointMeasure T) (nu : pointMeasure U), PairedHaar ψ e d mu nu ↔ PairedHaar ψ e' d' mu nu

end Langlands.Ngo.Nonstandard
