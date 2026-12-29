import Langlands.Endoscopy.Classification.LateFinite

/-! # Auxiliary determinant choices distinguishing rank-one parents -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global PacketTable.SimpleLifts

universe i
namespace Late

variable {K : Type} [Field K] [NumberField K]

/-- Two available marks for a line, in addition to the trivial character. -/
structure Marks (v : FinitePlace K) where
  ε : (FiniteCompletion K v)ˣ →ₜ* ℂˣ
  ρ : (FiniteCompletion K v)ˣ →ₜ* ℂˣ
  square : ε ^ 2 = 1
  otherSquare : ρ ^ 2 = 1
  nontrivial : ε ≠ 1
  unramified : ∀ a, a ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units → ε a = 1
  ramified : ∃ a ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units, ρ a ≠ 1
  tame : Tame ρ

namespace Marks
variable {v : FinitePlace K} (M : Marks v)
    {I : Type i} (m : I → ℕ+) (orth : I → Prop) (first other : I)

/-- Larger odd ranks have an unmarked line. Mark rank-one parents only. -/
def line (j : I) : (FiniteCompletion K v)ˣ →ₜ* ℂˣ :=
  if (m j).val = 1 then
    if j = first then M.ε else if j = other then M.ρ else 1
  else 1

/-- Each orthogonal plane has determinant `ε`. Alternating parents have
trivial determinant. -/
def det (j : I) : (FiniteCompletion K v)ˣ →ₜ* ℂˣ :=
  if orth j then M.ε ^ ((m j).val / 2) * M.line m first other j else 1

end Marks
end Late

/-- Finite auxiliary set `V` with one designated pair of parents per place.
The distinguished place `u` is separate. -/
def LateMarksStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {I : Type i} [Finite I] (m : I → ℕ+) (orth : I → Prop)
    (first : I) (u : FinitePlace K) (V : Finset (FinitePlace K)) (other : V → I)
    (σ : I → (InfiniteAdeles K)ˣ →ₜ* ℂˣ) (δ : I → (FiniteCompletion K u)ˣ →ₜ* ℂˣ),
    V.Nonempty → u ∉ V → (∀ v ∈ V, (2 : 𝓞 K) ∉ v.asIdeal) →
    (∀ j, σ j ^ 2 = 1) → (∀ j, δ j ^ 2 = 1) →
    (∀ j, ¬ orth j → Even (m j).val ∧ σ j = 1 ∧ δ j = 1) →
    ∃ (M : ∀ v : V, Late.Marks v.val) (ω : I → HeckeCharacter K),
      (∀ j, ω j ^ 2 = 1 ∧ (ω j).atInfinity = σ j ∧ (ω j).finiteComponent u = δ j ∧
        (¬ orth j → ω j = 1) ∧ (orth j → (m j).val = 2 → ω j ≠ 1)) ∧
      (∀ v : V, (∀ j, (ω j).finiteComponent v.val = (M v).det m orth first (other v) j) ∧
        ∀ j, (m j).val = 1 → (j = first ∨ j = other v) →
          (ω j).finiteComponent v.val ≠ 1 ∧
          ∀ k, j ≠ k → (ω j).finiteComponent v.val ≠ (M v).line m first (other v) k) ∧
      ∀ v, v ≠ u → v ∉ V →
        ((2 : 𝓞 K) ∈ v.asIdeal → ∀ j, (ω j).finiteComponent v = 1) ∧
        (∀ j, Tame ((ω j).finiteComponent v)) ∧
        ∀ i j, ¬ (ω i).IsUnramifiedAt v → ¬ (ω j).IsUnramifiedAt v → i = j

end Langlands.Endoscopy.Classification
