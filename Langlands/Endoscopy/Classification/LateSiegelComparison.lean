import Langlands.Endoscopy.Classification.LateSimpleIsolation

/-! # Descent of the two simple contributions to the common Siegel Levi -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
open HeckeSpectrum
universe u v w b i r m

namespace Late.Siegel
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    {P : HeckeParameter Z K A N} {E : Type i} {W : Type r} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem Z E}
    {C' : ℝ → B.Classes} {J : B.SimpleFamily P C' L a}

abbrev Tests (J : B.SimpleFamily P C' L a) (d : J.simple) := (B.Y d.val).D.symmetric (J.σ d.val)

def includeTest (d : J.simple) : Tests J d →ₗ[ℂ] (B.Y d.val).D.space :=
  Submodule.inclusion (show Tests J d ≤ (B.Y d.val).D.space from fun _ h => h.1)

def value (ψ : LinearParameters A N) (d : J.simple) : Tests J d →ₗ[ℂ] ℂ :=
  (B.contribution P id C' ψ d.val).comp (includeTest d)

/-- The two determinant-one data, their outer orders and their projections to
one common image of Siegel descent. -/
structure Pair (ψ : LinearParameters A N) (d e : J.simple) (M : Type m) [AddCommGroup M]
    [Module ℂ M] where
  det : J.Determinants
  even : Even N
  trivial : P.HasDeterminant ψ 1
  fst : det.η d = 1
  snd : det.η e = 1
  distinct : d ≠ e
  order : J.simple → ℂ
  orders : ∀ k, order k = 1 ∨ order k = 2
  weights : B.iota d.val * order d = B.iota e.val * order e
  left : Tests J d →ₗ[ℂ] M
  right : Tests J e →ₗ[ℂ] M
  ontoLeft : Function.Surjective left
  ontoRight : Function.Surjective right

/-- Compatible pairs from one twisted test with a linear-side evaluation and
lower-rank inputs. The first prediction includes its stable multiplicity. -/
def matched (R : HeckeRanks F K A) (ψ : LinearParameters A N) (C : ℝ → Z.U.ClassParts Z.D)
    (d e : J.simple) (target : Tests J d →ₗ[ℂ] ℂ) : Set (Tests J d × Tests J e) :=
  {p | ∃ (f : Z.D.space) (y : B.Tests) (pred : E → ℂ),
    (∀ k, (B.M k).Matches f (y k)) ∧ y d.val = includeTest d p.1 ∧ y e.val = includeTest e p.2 ∧
    pred d.val = target p.1 ∧ TwistedEvaluation.{u,v,w,b,i,r} P R ψ B C C' J d f y pred}

variable {ψ : LinearParameters A N} {d e : J.simple} {M : Type m} [AddCommGroup M] [Module ℂ M]

/-- Surjectivity onto the matching pairs is needed only after taking spans. -/
def Pair.Spans (D : Pair ψ d e M) (R : HeckeRanks F K A) (C : ℝ → Z.U.ClassParts Z.D)
    (target : Tests J d →ₗ[ℂ] ℂ) : Prop :=
  ∀ f g, D.left f = D.right g → (f,g) ∈ Submodule.span ℂ (matched.{u,v,w,b,i,r} R ψ C d e target)

/-- Both identities with the same form on the common image. -/
def Pair.Descends (D : Pair ψ d e M) (target : Tests J d →ₗ[ℂ] ℂ) (Λ : M →ₗ[ℂ] ℂ) : Prop :=
  (∀ f, value ψ d f = target f - D.order d * Λ (D.left f)) ∧
  (∀ g, value ψ e g = D.order e * Λ (D.right g))

end Late.Siegel

open Late.Siegel in
/-- Exceptional simple comparison in even degree. -/
def LateSiegelComparisonStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (ψ : LinearParameters A N),
    R.Below N → P.Separates → Function.Injective P.c → Elliptic A ψ.val.val →
    ∀ {E : Type i} {W : Type r} [Group W] [TopologicalSpace W]
      {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
      (B : HeckeSystem Z E) (C : ℝ → Z.U.ClassParts Z.D) (C' : ℝ → B.Classes)
      (J : B.SimpleFamily P C' L a) (d e : J.simple)
      {M : Type m} [AddCommGroup M] [Module ℂ M]
      (D : Pair ψ d e M) (target : Tests J d →ₗ[ℂ] ℂ),
      B.Specializes P id C C' → D.Spans.{u,v,w,b,i,r,m} R C target →
      (∀ k : J.simple, k ≠ d → k ≠ e → J.Excluded ψ k) ∧
      ∃! Λ : M →ₗ[ℂ] ℂ, D.Descends target Λ

end Langlands.Endoscopy.Classification
