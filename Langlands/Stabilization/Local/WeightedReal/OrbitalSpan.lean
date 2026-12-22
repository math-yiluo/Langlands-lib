import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic

/-! # Descent of orbital functionals to the span of orbital integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- The complex span of a family `O : T → P`. For a family of orbital integrals
indexed by points with chosen centralizer measures, this is the space
`D_orb` of MW V.1.3: the distributions spanned by orbital integrals. -/
def orbitalSpan {T : Type u} {P : Type v} [AddCommGroup P] [Module ℂ P] (O : T → P) :
    Submodule ℂ P :=
  Submodule.span ℂ (Set.range O)

theorem mem_orbitalSpan {T : Type u} {P : Type v} [AddCommGroup P] [Module ℂ P]
    (O : T → P) (t : T) : O t ∈ orbitalSpan O :=
  Submodule.subset_span ⟨t, rfl⟩

/-- Descent of a family `J` along a family `O` to the span of `O`.
The relation `r` is an equivalence relation on the index set. Related
indices change `O` and `J` by one common scalar. Values of `O` at pairwise
unrelated indices are independent: a vanishing finite combination has
vanishing terms. `J` vanishes wherever `O` does. Then there is exactly one
linear map on the span of `O` sending each `O t` to `J t`.

For orbital integrals, `r` is conjugacy, the scalar is the character of the
conjugating element, and the independence is that of orbital integrals on
distinct conjugacy classes. -/
def SpanDescentStatement {T : Type u} {P : Type v} {Q : Type w}
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (r : T → T → Prop) (O : T → P) (J : T → Q) : Prop :=
  Equivalence r →
    (∀ t s : T, r t s → ∃ c : ℂ, O s = c • O t ∧ J s = c • J t) →
    (∀ (s : Finset T) (a : T → ℂ), (s : Set T).Pairwise (fun t u => ¬ r t u) →
        ∑ t ∈ s, a t • O t = 0 → ∀ t ∈ s, a t • O t = 0) →
    (∀ t : T, O t = 0 → J t = 0) →
    ∃! L : orbitalSpan O →ₗ[ℂ] Q, ∀ t : T, L ⟨O t, mem_orbitalSpan O t⟩ = J t

end Langlands.Stabilization.Local.WeightedReal
