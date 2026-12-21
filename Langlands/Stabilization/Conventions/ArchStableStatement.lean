import Langlands.Endoscopy.Transfer.Archimedean
import Langlands.Endoscopy.SimultaneousTransfer.TransitionOrbit

/-! # Smooth changes of auxiliary data on stable forms -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Conventions
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

/-- Compatibility of the two quotient measures on a common rational class.
Corresponding cosets are represented by conjugators with the same image downstairs. -/
def AlignedOrbitMeasures {F : Type u} [RCLike F]
    {H J K V : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine J.X.left] [IsAffine V.X.left]
    [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
    {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (S : StableData E) (T : StableData B)
    (I : ChartIso θ σ) (p : Regular φ) (q : Regular ψ) : Prop :=
  ∃ Q : LeftQuotient ((rationalTwist φ).centralizer p.val) ≃ᵐ
      LeftQuotient ((rationalTwist ψ).centralizer q.val),
    MeasurePreserving Q (S.orbit p).ν (T.orbit q).ν ∧
    ∀ x y, rationalPoints.map I.group.hom (E.project x) = B.project y →
      Q (Quotient.mk _ x) = Quotient.mk _ y

/-- The common annihilator of all the indicated raw stable orbital integrals
also defines the stable quotient when the normalizing factors are nonzero. -/
def ArchStableStatement : Prop :=
  ∀ {F : Type u} [RCLike F] {H J K V : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
    [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
    {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (S : StableData E) (T : StableData B)
    (I : ChartIso θ σ) (w : rationalPoints J → rationalPoints V → ℂˣ)
    (W U : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [ChartedSpace W (rationalPoints J)] [ChartedSpace U (rationalPoints V)]
    (e : auxiliaryTests S W ≃ₗ[ℂ] auxiliaryTests T U),
    (∀ f p q, I.map (E.project p) = B.project q → (e f).val q = (w p q : ℂ) * f.val p) →
    (∀ (p : Regular φ) (q : Regular ψ), I.map (E.project p.val) = B.project q.val →
      AlignedOrbitMeasures S T I p q) →
    (∀ p q, I.map (E.project p) = B.project q → ∀ x y,
      rationalPoints.map I.group.hom (E.project x) = B.project y →
      w ((rationalTwist φ).conj x p) ((rationalTwist ψ).conj y q) = w p q) →
    (∀ p q r z, I.map (E.project p) = B.project q → I.map (E.project r) = B.project z →
      I.joint E B p q r z → w r z = w p q) →
    (∀ p q, I.paired E B p q → ∀ R : StableRepresentatives φ p,
      ∃ L : StableRepresentatives ψ q, ∀ f,
        stableOrbitalIntegral T q L (e f) = (w p.val q.val : ℂ) * stableOrbitalIntegral S p R f) ∧
    ∀ (R : ∀ p, StableRepresentatives φ p) (L : ∀ q, StableRepresentatives ψ q),
      (∀ q L' g, stableOrbitalIntegral T q L' (W := U) g = stableOrbitalIntegral T q (L q) g) →
      Dense {p | ∃ q, I.paired E B p q} → Dense {q | ∃ p, I.paired E B p q} →
      (∀ f : auxiliaryTests S W, Continuous fun p => stableOrbitalIntegral S p (R p) f) →
      (∀ g : auxiliaryTests T U, Continuous fun q => stableOrbitalIntegral T q (L q) g) →
      (∀ f, (∀ p, stableOrbitalIntegral S p (R p) f = 0) ↔
        (∀ q, stableOrbitalIntegral T q (L q) (e f) = 0)) ∧
      ∀ δ : Module.Dual ℂ (auxiliaryTests S W),
        (∀ f, (∀ p, stableOrbitalIntegral S p (R p) f = 0) → δ f = 0) ↔
        (∀ g, (∀ q, stableOrbitalIntegral T q (L q) g = 0) → e.symm.dualMap δ g = 0)

end Langlands.Stabilization.Conventions
