import Langlands.Stabilization.Global.HeckeReduction
import Langlands.Stabilization.Global.HeckeMultiplicity
import Langlands.Stabilization.Global.HeckePositive
import Langlands.Stabilization.Global.HeckeFamily

/-! # The discrete character sum over simple endoscopic data -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global

universe u i w

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
  {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}

/-- A system on the ambient group with a designated subset of simple data.
The coefficients at these data are positive real numbers. -/
structure HeckeSystem.SimpleFamily (B : HeckeSystem Z E) (P : HeckeParameter Z K A N)
    (C' : ℝ → B.Classes) (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) where
  datum : E → EndoscopicDatum L a
  ell : ∀ e, (datum e).IsElliptic
  σ : ∀ e, HeckeData.Symmetries F (B.Y e).G
  simple : Set E
  [affine : ∀ e, IsAffineHom (B.Y e).G.X.hom]
  [finiteType : ∀ e, LocallyOfFiniteType (B.Y e).G.X.hom]
  D : ∀ e : simple, HeckeDiscrete (B.Y e.val)
  invariant : ∀ e : simple, ℝ → (B.Y e.val).U.ClassParts (B.Y e.val).D
  weight : simple → ℝ
  positive : ∀ e, 0 < weight e
  coefficient : ∀ e, B.iota e.val = (weight e : ℂ)

variable {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}

namespace HeckeSystem.SimpleFamily

variable (J : B.SimpleFamily P C' L a)

/-- The stable classes and transfer here are precisely the ones in the ambient sum. -/
def stage (e : J.simple) : HeckeSimple F K A N where
  Z := Z
  P := P
  X := B.Y e.val
  affine := J.affine e.val
  finiteType := J.finiteType e.val
  D := J.D e
  T := (B.M e.val).T
  σ := J.σ e.val
  invariant := J.invariant e
  stable := fun t => C' t e.val

abbrev system := B.family J.datum J.ell J.σ

def volume (e : E) : HaarData (AdelicGroupPoints F (B.Y e).G) :=
  letI := J.finiteType e
  HeckeDiscrete.volume (B.Y e)

variable (t : ℝ) (c : Z.U.CA Z.D)

abbrev fibre (e : J.simple) :=
  (J.stage e).D.parts (B.M e.val).T.transfer.val t c

abbrev Index := Σ e : J.simple, ↥(J.fibre t c e)

/-- The actual compression trace, weighted once and extended by zero. -/
def traced (e : E) (Y : J.system.Fam) : ℂ :=
  if h : e ∈ J.simple then
    B.iota e * operatorTrace ((J.stage ⟨e,h⟩).D.operator (B.M e).T.transfer.val t c
      (B.representatives J.datum J.ell J.σ Y e))
  else 0

def Traceable : Prop :=
  ∀ (e : J.simple) f, IsTraceClass ((J.stage e).D.operator (B.M e.val).T.transfer.val t c f)

def FiniteMultiplicity : Prop :=
  ∀ (e : J.simple) (b : J.fibre t c e), FiniteDimensional ℂ ((J.stage e).D.multSpace b.val)

/-- For a fixed datum the set of contributing characters is finite uniformly
on each Hecke bound. -/
def Bounded : Prop :=
  ∀ e : J.simple, ∀ d : (B.Y e.val).D.Bound, ∃ U : Finset (J.fibre t c e),
    ∀ f : J.system.Test e.val, (B.Y e.val).D.HasBound d f.val →
      ∀ b ∉ U, (J.stage e).D.character b.val ⟨f.val, f.property.1⟩ = 0

/-- Each summand is represented by the corresponding irreducible copy. -/
abbrev Models := ∀ l : J.Index t c,
  {π // (J.stage l.1).D.Realizes l.2.val (J.stage l.1).σ π}

def expansion (M : J.Models t c) : FamilySystem.PositiveExpansion.{w,i,0,i,0} J.system where
  volume := J.volume
  I := J.Index t c
  coord l := l.1.val
  rep l := (M l).val
  irreducible l := (M l).property.1
  c l := J.weight l.1 * ((J.stage l.1).D.mult l.2.val : ℝ)
  nonneg l := mul_nonneg (J.positive l.1).le (Nat.cast_nonneg _)

end HeckeSystem.SimpleFamily

/-- Form the nonnegative character sum with its actual multiplicities.
If leading rows isolate its terms, a vanishing identity for the weighted
traces forces the entire selected discrete spectrum to be empty. -/
def HeckeWeightsStatement : Prop :=
  HeckeMultiplicityStatement.{0} → LeadingOrbitSumsStatement.{i,i,0,0,0} →
  HeckePositiveStatement.{w,i,0,i,0} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (t : ℝ) (c : Z.U.CA Z.D),
    J.Traceable t c →
    Nonempty (J.Models t c) ∧
    ∀ M : J.Models t c, let H := J.expansion t c M
    (∀ e Y, H.piece e Y = J.traced t c e Y) ∧
    (J.Bounded t c → H.Bounded) ∧
    (J.FiniteMultiplicity t c → ∀ l, 0 < H.c l) ∧
    (J.Bounded t c → J.FiniteMultiplicity t c → H.Isolates →
      (∀ Y, ∑' e, J.traced t c e Y = 0) →
      ∀ e : J.simple, J.fibre t c e = ∅ ∧
        ∀ f, operatorTrace ((J.stage e).D.operator (B.M e.val).T.transfer.val t c f) = 0)

end Langlands.Stabilization.Global
