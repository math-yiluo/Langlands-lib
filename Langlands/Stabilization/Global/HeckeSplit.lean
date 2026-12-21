import Langlands.Stabilization.Global.HeckeCorollary
import Langlands.Stabilization.Spectral.ProperRemainder

/-! # Main and proper traces in the comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u w r i
variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {κ : Type w}

/-- Normalized discrete induction with the actual family of proper Levi images.
The reference label initializes the proper terms before joint selection. -/
structure HeckeLevi (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (κ : Type w) where
  inductionData : InductionData F X.G
  B : Datum inductionData.hG A
  central : X.D.X = ⊥
  theta : B.θ = X.D.θ.toMulEquiv
  family : ProperFamily inductionData B κ
  inputs : ProperInputs.{w}
  reference : Label F X.G inductionData.hsmooth
  test : ∀ f : X.D.space, Integrable f.val (Measure.haar : Measure (AdelicGroupPoints F X.G))

namespace HeckeLevi
variable (H : HeckeLevi X A κ) {S : Finset (FinitePlace F)} (J : HeckeJoint X S)

abbrev terms (S : Finset (FinitePlace F)) :=
  H.family.terms H.inputs H.reference X.U.K S

/-- No selected inducing part at this label for any proper regular class. -/
def EmptyProper (T : Set J.pairs) : Prop :=
  ∀ a ∈ T, ∀ j : H.family.Pair,
    (selected (J.label a) X.U.K S H.B (H.terms S)).selected j.1 = ∅

variable [MeasurableSpace A] [BorelSpace A]

/-- The main trace, integrated over height frequencies at height zero. -/
def main (f : X.Level S) (a : J.pairs) : ℂ :=
  ∫ p, operatorTrace (mainOp (J.label a) X.U.K S H.B (H.test (includeLevel f)) p)

/-- The analogous trace on a proper selected induced space. -/
def proper (f : X.Level S) (j : H.family.Pair) (a : J.pairs) : ℂ :=
  ∫ p, operatorTrace ((piDisc (J.label a) X.U.K S H.B (H.terms S)
    (H.test (includeLevel f)) p).proper j)

variable [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]

def joint (f : X.Level S) (a : J.pairs) : ℂ :=
  coefficient (J.label a) X.U.K S H.B (H.terms S) (H.test (includeLevel f)) 0

/-- Fixed-radius trace formula input, including the bounds for separating
the main and proper sums. -/
structure AtRadius (t : ℝ) (I : X.D.space →ₗ[ℂ] ℂ) : Prop where
  omega : H.B.ω = J.twist.omega
  mainBound : ∀ f : X.Level S, AbsoluteTraces (fun (a : J.labels) p =>
    operatorTrace (mainOp a.val X.U.K S H.B (H.test (includeLevel f)) p))
  properBound : ∀ (f : X.Level S) j, AbsoluteTraces (fun (a : J.labels) p =>
    operatorTrace ((piDisc a.val X.U.K S H.B (H.terms S) (H.test (includeLevel f)) p).proper j))
  trace : ∀ f : X.Level S, I (includeLevel f) =
    atRadius X.U.K S H.B (H.terms S) (H.test (includeLevel f)) J.labels J.norms.imaginarySize t
  eigen : ∀ (f g : X.Level S) (h : X.U.SphericalTest S), g.val = convolve h f.val →
    ∀ a : J.pairs, J.radius a = t →
      H.joint J g a = transform h (J.family a).val * H.joint J f a
  finite : ∀ f, (J.family '' {a | J.radius a = t ∧ H.joint J f a ≠ 0}).Finite

/-- The proper contribution, with the regular-class weights applied exactly once. -/
def remainder (T : Set J.pairs) (f : X.Level S) : ℂ :=
  ∑ j : H.family.Pair, ((H.family.levi j.1).coefficient j.2.val : ℂ) *
    ∑' a : T, H.proper J f j a.val

variable {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q) (C : X.U.ClassParts X.D)

/-- At a fixed level the sum of the main and proper traces gives both the
invariant component and the endoscopic side on every system realizing it. -/
def Comparison (M : X.Level S → ℂ) : Prop :=
  let T := J.fibre (q ∘ classOf) t c
  ∀ f : X.Level S,
    HasSum (fun a : T => H.joint J f a.val) (X.component q C c (includeLevel f)) ∧
    Summable (fun a : T => ‖H.main J f a.val‖) ∧
    (∀ j, Summable (fun a : T => ‖H.proper J f j a.val‖)) ∧
    HasSum (fun a : T => H.main J f a.val) (M f) ∧
    (H.EmptyProper J T → H.remainder J T f = 0) ∧
    X.component q C c (includeLevel f) = M f + H.remainder J T f ∧
    ∀ {E : Type i} (B : HeckeSystem X E) (C' : B.Classes), B.ClassIdentity q C C' →
      ∀ g : B.Tests, B.Matching S f g →
      M f + H.remainder J T f =
        ∑ e ∈ B.active S, B.iota e *
          (B.Y e).component (q ∘ (B.M e).T.transfer.val) (C' e) c (g e)

/-- Ordinary normalization on a group with trivial split height. -/
def Ordinary : Prop :=
  (volume : Measure A) Set.univ = 1 ∧
  H.B.θ = .refl _ ∧ H.B.ω = 1 ∧ H.B.a = 1 ∧ H.B.ξ = 1 ∧ H.B.θa = 1 ∧
    H.B.U = LinearIsometryEquiv.refl ℂ _

end HeckeLevi

/-- Spectral expansion of both comparisons. On an ordinary group the main
term is the trace of the compression to the global discrete fibre. -/
def HeckeSplitStatement : Prop :=
  FixedRadiusStatement.{u,0,w} → HeckeJointStatement.{u,0,w,r} →
  HeckeOrdinaryStatement.{u} → HeckeLevelsStatement → HeckeDiscreteStatement.{r} →
  ∀ {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type w} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    (S : Finset (FinitePlace F)) (J : HeckeJoint X S)
    (t : ℝ) (I : X.D.space →ₗ[ℂ] ℂ) (R : X.U.LevelParts X.D) (C : X.U.ClassParts X.D),
    H.AtRadius J t I → ExpandsAt X.V I R → Expands X.V I R C →
    ∀ {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (c : Q),
    let T := J.fibre (q ∘ classOf) t c
    H.Comparison.{u,w,r,i} J q t c C (fun f => ∑' a : T, H.main J f a.val) ∧
    ∀ [Subsingleton A], H.Ordinary → ∀ D : HeckeDiscrete X,
      D.level S J.good = J → D.Covers q t c → (∀ f, IsTraceClass (D.operator q t c f)) →
      ∃! M, D.IsTrace q t c M ∧ D.AtLevels q t c M ∧
        H.Comparison.{u,w,r,i} J q t c C (fun f => M (includeLevel f))

end Langlands.Stabilization.Global
