import Langlands.Stabilization.Descent.GeometricCoefficients
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Equations for the recursive geometric coefficients -/

noncomputable section

namespace Langlands.Stabilization.Descent.GeometricCoefficients.System

open Global GroupScheme

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- The equations use a section only for the evaluation of the lower terms. -/
def Satisfies (S : System F V) (s : S.Lifts) (d : ∀ i : S.Inner, S.Values i.val) : Prop :=
  ∀ i, d i = (S.input i.val).invariant -
    S.transferred s i.val fun j => d (S.child i.val j)

/-- Stability is required only at the lower entries that are evaluated. -/
def StableBelow (S : System F V) (i : S.I) : Prop :=
  ∀ j O, (S.input (S.child i j).val).IsStable (S.SA (S.child i j) O)

/-- Uniqueness of the recursion, evaluation with other sections, the maximal
term identity and the torus case of MW VI.5.2 and VI.5.4. -/
def CoefficientEquationsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V),
    (∀ (s : S.Lifts) (d : ∀ i : S.Inner, S.Values i.val),
      S.Satisfies s d ↔ d = S.stableWith s) ∧
    (∀ (i : S.I), S.StableBelow i → ∀ s t : S.Lifts,
      S.transferred s i (fun j => S.SA (S.child i j)) =
        S.transferred t i (fun j => S.SA (S.child i j))) ∧
    ((∀ i : S.Inner, S.StableBelow i.val) → ∀ s : S.Lifts, S.stableWith s = S.SA) ∧
    (∀ i : S.Inner, S.AE i.val = (S.input i.val).invariant) ∧
    (∀ i : S.Inner, IsTorus (S.input i.val).X.group.G →
      S.rank i = 0 ∧ S.SA i = (S.input i.val).invariant)

end Langlands.Stabilization.Descent.GeometricCoefficients.System
