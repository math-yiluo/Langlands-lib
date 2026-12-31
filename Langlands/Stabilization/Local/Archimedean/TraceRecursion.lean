import Langlands.Stabilization.Local.Archimedean.TraceEstimates
import Langlands.Stabilization.Local.Archimedean.RationalWeightedCharacter

/-! # The recursively subtracted character in IX.8.4 (4)–(6) -/

noncomputable section
open scoped ComplexConjugate
namespace Langlands.Stabilization.Local.Archimedean
universe x t l a

/-- Data of the ordinary weighted character on a fixed discrete series
of twists. `C` indexes compactly supported test functions in the chart. -/
structure TraceRow (X : Type x) (C : Type t) where
  E : Type a
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  roots : Finset E
  m : Submodule ℝ E
  V : Type a
  [add : AddCommGroup V]
  [modV : Module ℂ V]
  A : Type a
  [ring : Ring A]
  [alg : Algebra ℂ A]
  family : IntertwiningFamily m V A
  tr : A →ₗ[ℂ] ℂ
  parameter : X → V
  integrated : X → C → A

attribute [instance] TraceRow.norm TraceRow.inner TraceRow.fd TraceRow.meas TraceRow.borel
  TraceRow.add TraceRow.modV TraceRow.ring TraceRow.alg

def TraceRow.J {X : Type x} {C : Type t} (D : TraceRow.{x,t,a} X C) (f : C) (ξ : X) : ℂ :=
  D.family.weightedCharacter D.roots D.tr (D.integrated ξ f) (D.parameter ξ)

/-- Fix the discrete pair and let the ambient Levi vary. `test` and `compact`
are the torus and ambient test spaces respectively. `descend` is the map
on torus tests induced by applying the proper Levi map to the lift. -/
structure TraceRecursion (X : Type x) where
  L : Type l
  lower : L → Finset L
  rank : L → ℕ
  lt : ∀ j, ∀ k ∈ lower j, rank k < rank j
  test : L → Type t
  compact : L → Type t
  P : ∀ j, TraceControl (test j)
  Q : ∀ j, TraceControl (compact j)
  unit : ∀ j f, (Q j).δ f = 1
  row : ∀ j, TraceRow.{x,t,a} X (compact j)
  lift : ∀ j, test j → compact j
  descend : ∀ j, (k : (lower j : Set L)) → test j → test k.val

namespace TraceRecursion
variable {X : Type x} (D : TraceRecursion.{x,t,l,a} X)

def step (u : ∀ j, D.test j → X → ℂ) (j : D.L) (φ : D.test j) : X → ℂ :=
  (D.row j).J (D.lift j φ) - ∑ k ∈ (D.lower j).attach, u k.val (D.descend j k φ)

def partialValue : ℕ → ∀ j, D.test j → X → ℂ
  | 0 => fun j φ => (D.row j).J (D.lift j φ)
  | n + 1 => D.step (partialValue n)

def value (j : D.L) := D.partialValue (D.rank j) j

def Bounds [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  (∀ j, (D.Q j).Rapid (D.row j).J) ∧
  (∀ j, (D.P j).Controls (D.Q j) (D.lift j)) ∧
  (∀ j k, (D.P j).Controls (D.P k.val) (D.descend j k))

end TraceRecursion

/-- The recursive solution of (6) is unique and satisfies the uniform
bounds, including the conjugated coefficients of the discrete formula. -/
def TraceRecursionStatement : Prop :=
  TraceEstimatesStatement.{t,t,x,x} →
  ∀ {X : Type x} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : TraceRecursion.{x,t,l,a} X), D.Bounds →
    D.value = D.step D.value ∧
    (∀ u, u = D.step u → u = D.value) ∧
    (∀ j, (D.P j).Rapid (D.value j)) ∧
    (∀ {T : Type t} (P : TraceControl T) (j : D.L) (r : T → D.test j),
      P.Controls (D.P j) r → ∀ c : ℂ, P.Rapid (fun a ξ => c * conj (D.value j (r a) ξ)))

end Langlands.Stabilization.Local.Archimedean
