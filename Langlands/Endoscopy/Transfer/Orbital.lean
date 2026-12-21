import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows

/-! # Raw orbital integrals for local transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

section Full
variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {dg : Measure A}

/-- The full stabilizer quotient in KS §5.5. The value is extended by zero
when the character does not descend. -/
def twistedOrbitalIntegral (θ : A ≃* A) (p : A)
    (m : OrbitMeasure dg ((TwistedSpace.ofAut θ).centralizer p))
    (ω : A →* ℂˣ) (f : A → ℂ) : ℂ :=
  orbital (TwistedSpace.ofAut θ) p le_rfl m ω f

/-- The ordinary integral has both trivial twist and trivial character. -/
abbrev orbitalIntegral (p : A)
    (m : OrbitMeasure dg ((TwistedSpace.ofAut (MulEquiv.refl A)).centralizer p))
    (f : A → ℂ) : ℂ :=
  twistedOrbitalIntegral (MulEquiv.refl A) p m 1 f

end Full

section Local
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J} {E : Auxiliary β φ}

/-- At a strongly regular point in the source chart, without a discriminant. -/
def sourceOrbital (D : Source α) (p : Regular α) (f : SchwartzBruhat (rationalPoints G)) : ℂ :=
  twistedOrbitalIntegral (rationalPoints.mapEquiv α) p.val (D.full p) D.ω f

/-- The test lives on the extension. The integrating group is the group downstairs. -/
def auxiliaryOrbital (S : Stable E) (p : Regular φ) (f : E.testSpace S.χ) : ℂ :=
  ∫ q, E.restriction S.χ S.action p (S.projection p) f q ∂(S.measures p).ν

/-- One lift for every rational class in the geometric class upstairs. -/
def stableOrbitalIntegral (S : Stable E) (p : Regular φ) (R : StableRepresentatives φ p)
    (f : E.testSpace S.χ) : ℂ :=
  ∑ q ∈ R.reps, auxiliaryOrbital S q f

end Local

/-- Comparison with the trace formula, convergence and change of centralizer
on the source, and central covariance for arbitrary stable transversals. -/
def OrbitalStatement : Prop :=
  (∀ {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (dg : Measure A) [dg.IsHaarMeasure] (p : A) (f : A → ℂ),
    (∀ (θ : A ≃* A) (m : OrbitMeasure dg ((TwistedSpace.ofAut θ).centralizer p)),
      twistedOrbitalIntegral θ p m 1 f = TraceFormula.twistedOrbitalIntegral θ p m.ν f) ∧
    ∀ m : OrbitMeasure dg ((TwistedSpace.ofAut (MulEquiv.refl A)).centralizer p),
      orbitalIntegral p m f = TraceFormula.orbitalIntegral p m.ν f) ∧
  (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (D : Source α), D.Converges ∧
    ∀ (p : Regular α) (f : SchwartzBruhat (rationalPoints G)),
      Integrable (weightedOrbit (rationalTwist α) p.val le_rfl D.ω f) (D.full p).ν ∧
      (D.index p : ℂ)⁻¹ * orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω f =
        sourceOrbital D p f ∧
      (¬ (rationalTwist α).centralizer p.val ≤ D.ω.ker →
        orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω f = 0)) ∧
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (β : H ≅ H) (φ : J ≅ J) (E : Auxiliary β φ) (S : Stable E), S.Converges ∧
    (S.Coherent → ∀ (p q : Regular φ) (R : StableRepresentatives φ p)
      (T : StableRepresentatives φ q) (c : rationalPoints E.C.toGrp),
      geometricConjugate φ (E.includeCenter c * p.val) q.val → ∀ f : E.testSpace S.χ,
      stableOrbitalIntegral S q T f = ((S.χ c)⁻¹ : ℂˣ).val * stableOrbitalIntegral S p R f)

end Langlands.Endoscopy.Transfer
