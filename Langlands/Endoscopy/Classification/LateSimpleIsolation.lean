import Langlands.Endoscopy.Classification.LateLowerLifts
import Langlands.Endoscopy.Classification.LateStableValues
import Langlands.Stabilization.Global.HeckeDeterminant

/-! # Removing proper products and isolating one simple datum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
open HeckeSpectrum
universe u v w b i r

namespace Late

/-- Two lower class expansions at the composite transfer and the factorization
of the specified lifts over their pairs of labels. -/
def ProperValue {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z X : HeckeStage F}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (ψ : LinearParameters A N)
    {I : Type i} (H : HeckeSystem X I) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
    (C' : ℝ → H.Classes) (e : I) (f : (H.Y e).D.space) (σ : HeckeData.Symmetries F (H.Y e).G)
    {J : Type b} (order : J → ℕ) (sign value : J → ℂ) : Prop :=
  ∃ (D : ClassProduct P R (P.t ψ) (P.c ψ) (Y := H.Y e) σ
        (q ∘ (H.M e).T.transfer.val) (C' (P.t ψ) e))
    (hf : f.val ∈ (H.Y e).D.symmetric σ),
      Nonempty ((D.fibre (ψ := ψ) ⟨f.val,hf⟩).LiftFibres.{u,v,w,b} order sign value)

/-- An independent evaluation of the twisted linear distribution by the expected
terms, with the lower-rank inputs needed to evaluate nonsimple data. -/
structure TwistedEvaluation {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    {E : Type i} {W : Type r} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (ψ : LinearParameters A N)
    (B : HeckeSystem Z E) (C : ℝ → Z.U.ClassParts Z.D) (C' : ℝ → B.Classes)
    (J : B.SimpleFamily P C' L a) (i : J.simple) (f : Z.D.space) (y : B.Tests)
    (pred : E → ℂ) : Prop where
  sum : HasSum (fun e => B.iota e * pred e) (P.form id C ψ f)
  other : ∀ e : J.simple, e ≠ i → pred e.val = 0
  proper : ∀ e, e ∉ J.simple → (y e = 0 ∧ pred e = 0) ∨
    ∃ (U : Type b) (_ : Fintype U) (order : U → ℕ) (sign value : U → ℂ),
      ProperValue.{u,v,w,b,i} P R ψ B id C' e (y e) (J.σ e) order sign value ∧
      pred e = ∑ p, (order p : ℂ)⁻¹ * (sign p * value p)

end Late

/-- The sum on simple data at one matched test and the determinant criterion
for the simple input of the ordinary comparison. -/
def LateSimpleIsolationStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (ψ : LinearParameters A N),
    R.Below N → P.Separates → Function.Injective P.c → Elliptic A ψ.val.val →
    ∀ {E : Type i} {W : Type r} [Group W] [TopologicalSpace W]
      {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
      (B : HeckeSystem Z E) (C : ℝ → Z.U.ClassParts Z.D) (C' : ℝ → B.Classes)
      (J : B.SimpleFamily P C' L a) (i : J.simple) (f : Z.D.space) (y : B.Tests) (pred : E → ℂ),
      B.Specializes P id C C' → (∀ e, (B.M e).Matches f (y e)) →
      Late.TwistedEvaluation.{u,v,w,b,i,r} P R ψ B C C' J i f y pred →
      let V := fun e => B.contribution P id C' ψ e (y e)
      HasSum (fun d : J.simple => B.iota d.val * V d.val) (B.iota i.val * pred i.val) ∧
      (∀ D : J.Determinants, P.HasDeterminant ψ (D.η i) → (D.η i ≠ 1 ∨ Odd N) →
        Late.IsolatedSimple.{u,i} P ψ (V i.val) (pred i.val))

end Langlands.Endoscopy.Classification
