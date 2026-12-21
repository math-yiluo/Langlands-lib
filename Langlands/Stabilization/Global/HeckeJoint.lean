import Langlands.Stabilization.Global.HeckeComparison
import Langlands.Stabilization.Spectral.FixedRadius
import Langlands.Stabilization.Spectral.AdelicSpectralNorms

/-! # Joint infinitesimal and spherical labels on an adelic Hecke level -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u v w r
variable {F : Type} [Field F] [NumberField F]

/-- The spectral labels occurring at a fixed level with a Satake family for
 each outside character. The pair set can retain infinitely many infinitesimal
 characters. -/
structure HeckeJoint (X : HeckeStage F) [IsAffineHom X.G.X.hom]
    [LocallyOfFiniteType X.G.X.hom] (S : Finset (FinitePlace F)) where
  good : X.V ⊆ S
  twist : AdelicTwist F X.G
  theta : ∀ x, X.D.θ x = Langlands.TraceFormula.AdelicGroupAutomorphism.adelicAut F twist.theta x
  compact : twist.K = X.D.K
  norms : AdelicSpectralNorms twist
  K : CompactOpenLevel (awayPoints F X.G S)
  level : K.subgroup.map (awayPoints F X.G S).subtype =
    CanonicalSelectedTrace.outside (G := X.G) X.U.K S
  pairs : Set (CanonicalInfinitesimalCharacter F X.G twist.smooth ×
    (LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ))
  family : pairs → X.U.CAAt X.D S
  satake : ∀ a : pairs, ∀ v (h : v ∉ S) g,
    (heckeLabel twist.smooth S K a.val).c (atOnePlace F X.G v g) =
      X.U.eval v ((family a).val.value v h) g

namespace HeckeJoint
variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {S : Finset (FinitePlace F)} (J : HeckeJoint X S)

abbrev label (a : J.pairs) := heckeLabel J.twist.smooth S J.K a.val

def labels : Set (Label F X.G J.twist.smooth) := heckeLabel J.twist.smooth S J.K '' J.pairs

def radius (a : J.pairs) := J.norms.imaginarySize a.val.1

/-- One fibre at radius `t`. The projection may be the identity, the map to
 global classes, or the composition with an endoscopic transfer. -/
def fibre {Q : Type r} (q : ↥(X.U.CAAt X.D S) → Q) (t : ℝ) (c : Q) : Set J.pairs :=
  {a | J.radius a = t ∧ q (J.family a) = c}

end HeckeJoint

/-- At zero height, identify both the level expansion and every regrouped class
component with the joint spectral sum. Separate the trace on the discrete
space from each independent proper compression before summing over the fibre. -/
def HeckeJointStatement : Prop :=
  FixedRadiusStatement.{u,v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (S : Finset (FinitePlace F)) (J : HeckeJoint X S)
    {hG : IsConnectedReductive X.G} {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Datum hG A) {κ : Type w}
    {levi : κ → LeviDatum (AdelicGroupPoints F X.G) (AdelicGroupPoints.rationalSubgroup F X.G) B.θ}
    {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
    [∀ l, CompleteSpace (HP l)]
    {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
    [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
    (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F X.G)) B.θ B.ω B.a
      (AdelicGroupPoints.rationalSubgroup F X.G) levi HP HQ)
    [Fintype κ] [∀ l, Fintype (RegularClass (levi l))],
    X.D.X = ⊥ → B.θ = X.D.θ.toMulEquiv → B.ω = J.twist.omega →
    ∀ (test : ∀ f : X.Level S, Integrable f.val (Measure.haar : Measure (AdelicGroupPoints F X.G)))
      (t : ℝ) (I : X.D.space →ₗ[ℂ] ℂ) (R : X.U.LevelParts X.D) (C : X.U.ClassParts X.D),
    ExpandsAt X.V I R → Expands X.V I R C →
    (∀ f, AbsoluteTraces (fun (j : J.labels) p =>
      operatorTrace (mainOp j.val X.U.K S B (test f) p))) →
    (∀ f i, AbsoluteTraces (fun (j : J.labels) p =>
      operatorTrace ((piDisc j.val X.U.K S B P (test f) p).proper i))) →
    (∀ f : X.Level S, I (includeLevel f) =
      atRadius X.U.K S B P (test f) J.labels J.norms.imaginarySize t) →
    let term := fun (f : X.Level S) (a : J.pairs) =>
      coefficient (J.label a) X.U.K S B P (test f) 0
    (∀ (f g : X.Level S) (h : X.U.SphericalTest S), g.val = convolve h f.val →
      ∀ a : J.pairs, J.radius a = t → term g a = transform h (J.family a).val * term f a) →
    (∀ f, (J.family '' {a | J.radius a = t ∧ term f a ≠ 0}).Finite) →
    ∀ f : X.Level S,
    let main := fun a : J.pairs => ∫ p, operatorTrace (mainOp (J.label a) X.U.K S B (test f) p)
    let proper := fun (i : Σ l, RegularClass (levi l)) (a : J.pairs) =>
      ∫ p, operatorTrace ((piDisc (J.label a) X.U.K S B P (test f) p).proper i)
    let sums := fun (T : Set J.pairs) (z : ℂ) =>
      HasSum (fun a : T => term f a.val) z ∧
      Summable (fun a : T => ‖main a.val‖) ∧
      (∀ i, Summable (fun a : T => ‖proper i a.val‖)) ∧
      z = (∑' a : T, main a.val) + ∑ i : Σ l, RegularClass (levi l),
        ((levi i.1).coefficient i.2.val : ℂ) * ∑' a : T, proper i a.val
    (∀ b, sums (J.fibre id t b) (R S f b)) ∧
    ∀ {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (c : Q),
      sums (J.fibre (q ∘ classOf) t c) (X.component q C c (includeLevel f))

end Langlands.Stabilization.Global
