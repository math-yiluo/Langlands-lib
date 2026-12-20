import Langlands.Endoscopy.Tempered.SimultaneousTestsStatement
import Langlands.LinearAlgebra.FiniteRankTensorTrace
import Mathlib.MeasureTheory.Integral.Pi

/-! # Intrinsic traces on the finite stages of the simultaneous test construction -/

noncomputable section
open scoped Classical TensorProduct
open MeasureTheory
namespace Langlands.Endoscopy.Tempered
universe x c g v f h s a w y k r d b e
namespace Simultaneous

/-- The operator has finite rank and trace `z`. Every finite choice of vectors and
linear forms recovering the image computes this same number. -/
def HasFiniteTrace {V : Type*} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) (z : ℂ) : Prop :=
  (∃ T : finiteRankEnd V, T.val = A ∧ FiniteRankEnd.trace T = z) ∧
  ∀ (n : ℕ) (u : Fin n → V) (ℓ : Fin n → Module.Dual ℂ V),
    (∀ t, A t = ∑ j, ℓ j (A t) • u j) → (∑ j, ℓ j (A (u j))) = z

/-- A representation space with two endomorphisms and a scalar integrand at one
fixed test. This forgets the type of the test, which can vary with the place. -/
structure Evaluation where
  V : Type v
  [add : AddCommGroup V]
  [module : Module ℂ V]
  R : Module.End ℂ V
  action : Module.End ℂ V
  G : Type g
  [measurable : MeasurableSpace G]
  μ : Measure G
  integrand : G → ℂ

attribute [instance] Evaluation.add Evaluation.module Evaluation.measurable

variable {F : Type f} {X : Type x} {L : Lifts.{x,c} X}

/-- The scalar integrand sums the diagonal matrix coefficients in the supplied
trace coordinates, with the same test and measure as the block. -/
def Model.evaluation {H : Space F} (M : Model H) (p : F) : Evaluation where
  V := M.V
  R := M.R
  action := M.action p
  G := H.G
  μ := H.μ
  integrand y := H.eval p y * ∑ j, M.dual p j (M.R (M.π y (M.basis p j)))

def Place.evaluation (P : Place L F) (i : X) (p : F) : Evaluation :=
  (P.operator (P.loc.normalizer (L.u i))).evaluation p

/-- Use the same localization, source components and exceptional set as `Family.blocks`. -/
def Family.evaluations (D : Family L F) (i : X) (m : D.Source) (T : Finset D.W) :
    ((Option D.S ⊕ D.A) ⊕ ↥T) → Evaluation
  | .inl (.inl none) => D.distinguished.evaluation i m.f
  | .inl (.inl (some j)) => (D.aux j).evaluation i (m.p j)
  | .inl (.inr j) => (D.arch j).evaluation i (m.t j)
  | .inr j => (D.away j.val).evaluation i (m.away j.val)

/-- A possibly different matrix for the same operator on a finite space containing
its image. Only reconstruction on the image and the matrix entries are needed. -/
def Evaluation.Presents (E : Evaluation) (B : Block) : Prop :=
  ∃ (u : Fin B.n → E.V) (ℓ : Fin B.n → Module.Dual ℂ E.V),
    (∀ t, E.R (E.action t) = ∑ j, ℓ j (E.R (E.action t)) • u j) ∧
    ∀ j k, B.matrix j k = ℓ j (E.R (E.action (u k)))

/-- Trace of the tensor of intertwiners composed with the tensor of integrated
actions, its invariance under local coordinate changes, and its evaluation with
the product of the given measures. -/
def TensorTrace {I : Type*} [Fintype I] [DecidableEq I] (E : I → Evaluation) (z : ℂ) : Prop :=
  HasFiniteTrace ((PiTensorProduct.map fun j => (E j).R).comp
    (PiTensorProduct.map fun j => (E j).action)) z ∧
  (∀ B : I → Block, (∀ j, (E j).Presents (B j)) → (tensor B).trace = z) ∧
  ((∀ j, SigmaFinite (E j).μ) →
    Integrable (fun t : ∀ j, (E j).G => ∏ j, (E j).integrand (t j))
      (Measure.pi fun j => (E j).μ) ∧
    (∫ t : ∀ j, (E j).G, ∏ j, (E j).integrand (t j) ∂(Measure.pi fun j => (E j).μ)) = z)

end Simultaneous
open Simultaneous

/-- The local matrix and every finite stage compute the intrinsic trace,
independently of the coordinates used to contain the image. -/
def SimultaneousTraceStatement : Prop :=
  (∀ {F : Type f} {H : Space.{g,f} F} (M : Model.{g,v,f} H) (p : F),
    HasFiniteTrace (M.R.comp (M.action p)) (M.block p).matrix.trace) ∧
  ∀ {X : Type x} {L : Lifts.{x,c} X} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} L F) (i : X),
    (∀ (m : D.Source) (T : Finset D.W), TensorTrace (D.evaluations i m T) (D.operator i m T)) ∧
    ∀ (z : D.Test) (T : Finset D.W), z.extra ⊆ T →
      (∀ j ∈ T, j ∉ z.extra → ((D.away j).block i (D.basic j)).matrix.trace = 1) →
      TensorTrace (D.evaluations i z.src T) (D.comparison.operatorTerm i z)

end Langlands.Endoscopy.Tempered
