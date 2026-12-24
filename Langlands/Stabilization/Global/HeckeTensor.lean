import Langlands.Stabilization.Global.SupplementaryTraces
import Langlands.Analysis.OperatorTraceStatement
import Mathlib.MeasureTheory.Integral.Pi

/-! # Character products on the fixed space of the outside compact group -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.Stabilization.Global

universe z t

namespace TestAction

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {Q : Submodule ℂ (H → ℂ)} (R : TestAction.{z} M Q)

def Fixed (U : Set H) (x : R.V) : Prop := ∀ g ∈ U, R.π g x = x

def Invariant (U : Set H) (f : Q) : Prop := ∀ g ∈ U, ∀ x, f.val (g * x) = f.val x

variable {S : Type} [Fintype S] {G : S → Type} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] {N : ∀ v, HaarData (G v)}
  {D : ∀ v, Submodule ℂ (G v → ℂ)} (P : ∀ v, TestAction.{t} (N v) (D v))

/-- Haar disintegration and Hilbert coordinates for a restricted tensor
product. The outside unit can include an inverse central character. -/
structure ProductBasis (U : Set H) (u : H → ℂ) (p : H → ∀ v, G v) where
  c : ℝ
  positive : 0 < c
  sigma : ∀ v, SigmaFinite (N v).vol
  support : letI := M.measurable
            MeasurableSet (Function.support u)
  measure : letI := M.measurable
            letI : ∀ v, MeasurableSpace (G v) := fun v => (N v).measurable
            MeasurePreserving p (M.vol.restrict (Function.support u))
              (ENNReal.ofReal c • Measure.pi (fun v => (N v).vol))
  I : S → Type t
  B : ∀ v, HilbertBasis (I v) ℂ (P v).V
  extra : Type z
  basis : HilbertBasis ((∀ v, I v) ⊕ extra) ℂ R.V
  fixed : ∀ i, R.Fixed U (basis (.inl i))
  complement : ∀ x, R.Fixed U x → ∀ j, Inner.inner ℂ (basis (.inr j)) x = 0
  tensor : ∀ x ∈ Function.support u, ∀ i j,
    u x * Inner.inner ℂ (basis (.inl i)) (R.π x (basis (.inl j))) =
      ∏ v, Inner.inner ℂ (B v (i v)) ((P v).π (p x v) (B v (j v)))

end TestAction

/-- Left invariance gives the fixed-space constraint. On the tensor
coordinates the integrated diagonal and the trace factor with the same
Haar scalar. -/
def HeckeTensorStatement : Prop :=
  OperatorTraceBasisStatement.{z,max t z} → OperatorTraceBasisStatement.{t,t} →
  OperatorTraceLinearityStatement.{z} →
  ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (R : TestAction.{z} M Q)
    (U : Set H) (f : Q), TestAction.Invariant U f →
    (∀ x, R.Fixed U (R.act f x)) ∧
    ((∀ x, R.Fixed U x → x = 0) → R.act f = 0 ∧ operatorTrace (R.act f) = 0) ∧
    ∀ {S : Type} [Fintype S] {G : S → Type} [∀ v, Group (G v)]
      [∀ v, TopologicalSpace (G v)] {N : ∀ v, HaarData (G v)}
      {D : ∀ v, Submodule ℂ (G v → ℂ)} (P : ∀ v, TestAction.{t} (N v) (D v))
      (u : H → ℂ) (p : H → ∀ v, G v) (C : R.ProductBasis P U u p)
      (b : ℂ) (g : ∀ v, D v),
    (∀ x, f.val x = b * (∏ v, (g v).val (p x v)) * u x) →
    (∀ i, inner ℂ (C.basis (.inl i)) (R.act f (C.basis (.inl i))) =
      b * (C.c : ℂ) * ∏ v, inner ℂ (C.B v (i v)) ((P v).act (g v) (C.B v (i v)))) ∧
    (∀ j, inner ℂ (C.basis (.inr j)) (R.act f (C.basis (.inr j))) = 0) ∧
    operatorTrace (R.act f) = b * (C.c : ℂ) * ∏ v, operatorTrace ((P v).act (g v))

end Langlands.Stabilization.Global
