import Langlands.Stabilization.Descent.CentralizerDescent
import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # The two parameter comparisons in MW VII.3.2–3.6 -/

noncomputable section

open scoped Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients.System.Parameters

open Global

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} (P : S.Parameters)

abbrev Centralizers := ∀ i : S.Inner, ∀ x, P.CentralizerData i x

/-- The auxiliary stable distribution on the inner occurrences. -/
def descended (R : P.Places) (D : P.Centralizers) (i : S.Inner) : P.Values i.val :=
  fun x => (D i x).auxiliary (R i.val)

/-- The right hand side of VII.3.3 with the principal term separated. -/
def expansion (R : P.Places) (D : P.Centralizers) (i : S.I) : P.Values i :=
  P.transferred i (fun j => P.descended R D (S.child i j)) +
    if h : (S.input i).X.QuasiSplitInner then P.descended R D ⟨i, h⟩ else 0

/-- Theorem VII.3.2. -/
def VII32Statement {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers) : Prop :=
  ∀ (i : S.Inner) x, (R i.val).Good x → P.SA i x = P.descended R D i x

/-- Theorem VII.3.3. -/
def VII33Statement {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers) : Prop :=
  ∀ i x, (R i).Good x → x ∉ (P.data i).exceptional →
    (P.data i).invariant x = P.expansion R D i x

/-- The inner case does not occur in the list of III.6.2. -/
def InnerExclusion : Prop := ∀ i : S.Inner, ¬ (S.input i.val).X.Particular

/-- Induction hypothesis for the implication of VII.3.4, across all systems
and number fields at dimensions strictly below `n`. -/
def DescentBelow (n : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers),
    P.RootComparison R → InnerExclusion (S := S) → P.VII33Statement R D →
    ∀ i : S.Inner, S.rank i < n → ∀ x, (R i.val).Good x → P.SA i x = P.descended R D i x

/-- The induction step and the consequences at `S(X) ⊆ V`. The comparison
of the two expansions at the end also applies to exceptional parameters. -/
def ParameterDescentStatement : Prop :=
  (∀ n, DescentBelow.{u} n → DescentBelow.{u} (n + 1)) ∧
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers),
    P.RootComparison R → InnerExclusion (S := S) → P.VII33Statement R D →
    P.VII32Statement R D ∧
    (∀ (i : S.Inner) x, (R i.val).Good x → (S.input i.val).IsStable (P.SA i x)) ∧
    (∀ i x, (R i).Good x → x ∉ (P.data i).exceptional → P.AE i x = (P.data i).invariant x) ∧
    (∀ i x, (R i).Good x → P.expansion R D i x = P.AE i x) ∧
    (P.VII110iStatement → ∀ i x, (R i).Good x → (P.data i).invariant x = P.expansion R D i x)

end Langlands.Stabilization.Descent.GeometricCoefficients.System.Parameters
