import Langlands.Covering.KazhdanPatterson.KPSegmentWordScalars
import Langlands.Representation.Classification.SegmentFullJacquetCentral

/-! # Separating block-permutation words by weighted central scalars -/

namespace Langlands.KazhdanPatterson

open scoped BigOperators
open SegmentFullJacquet (adjacentSwap)

/-- Base `m + 1` weights for all positions. -/
def fullWordWeight (m : ℕ) (i : Fin m) : ℕ := (m + 1) ^ i.val

/-- Base `m + 1` weights vanishing at the adjacent pair `k, k + 1`. -/
def singletonWordWeight (m k : ℕ) (i : Fin m) : ℕ :=
  if i.val = k ∨ i.val = k + 1 then 0 else (m + 1) ^ i.val

/-- The scalar of a word under a weighted product of geometric block scalars. -/
noncomputable def geometricWordScalar {m : ℕ} (α : ℂ) (β : ℝ) (weight : Fin m → ℕ)
    (e : Equiv.Perm (Fin m)) : ℂ :=
  ∏ i, (α * (β : ℂ) ^ (e i).val) ^ weight i

theorem geometricWordScalar_fullWordWeight_injective {m : ℕ} {α : ℂ} (hα : α ≠ 0) {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    Function.Injective (geometricWordScalar (m := m) α β (fullWordWeight m)) := by
  intro v w h
  have hs := (geometricWordScalar_eq_iff α hα β hβ₀ hβ₁ (fullWordWeight m) v w).mp h
  have hd : (fun i => (v i).val) = fun i => (w i).val :=
    SegmentFullJacquet.digits_sum_injective (b := m + 1)
      (fun i => (v i).isLt.trans (Nat.lt_succ_self _))
      (fun i => (w i).isLt.trans (Nat.lt_succ_self _)) hs
  exact Equiv.ext fun i => Fin.ext (congrFun hd i)

private theorem sum_singletonWordWeight {m k : ℕ} (v : Equiv.Perm (Fin m)) :
    ∑ i, (v i).val * singletonWordWeight m k i = adjacentSingletonWeight k v := by
  unfold adjacentSingletonWeight singletonWordWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem geometricWordScalar_singletonWordWeight_eq {m k : ℕ} (hk : k + 1 < m) {α : ℂ}
    (hα : α ≠ 0) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {e e' : Equiv.Perm (Fin m)}
    (h : geometricWordScalar α β (singletonWordWeight m k) e =
      geometricWordScalar α β (singletonWordWeight m k) e') :
    e' = e ∨ e' = e * adjacentSwap k hk := by
  have hs := (geometricWordScalar_eq_iff α hα β hβ₀ hβ₁ (singletonWordWeight m k) e e').mp h
  rw [sum_singletonWordWeight, sum_singletonWordWeight] at hs
  exact eq_or_eq_adjacentSwap_of_singletonWeight_eq hk hs.symm

theorem geometricWordScalar_singletonWordWeight_swap {m k : ℕ} (hk : k + 1 < m) (α : ℂ)
    (β : ℝ) (e : Equiv.Perm (Fin m)) :
    geometricWordScalar α β (singletonWordWeight m k) (e * adjacentSwap k hk) =
      geometricWordScalar α β (singletonWordWeight m k) e := by
  unfold geometricWordScalar
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.val = k ∨ i.val = k + 1
  · simp [singletonWordWeight, hi]
  · have hne₁ : i ≠ ⟨k, by omega⟩ := fun h => hi (Or.inl (congrArg Fin.val h))
    have hne₂ : i ≠ ⟨k + 1, hk⟩ := fun h => hi (Or.inr (congrArg Fin.val h))
    simp only [adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne₁ hne₂]

/-- Abstract assembly: weighted products of central elements acting on each word by geometric
block scalars give a word-separating central element and, for each adjacent pair, an element
separating words up to the transposition. -/
theorem exists_word_separation_of_blockScalars {M : Type*} [Group M] {m : ℕ}
    {V : Equiv.Perm (Fin m) → Type*} [∀ e, AddCommGroup (V e)] [∀ e, Module ℂ (V e)]
    (ρ : ∀ e, Representation ℂ M (V e)) (zC : Fin m → Subgroup.center M) {α : ℂ} (hα : α ≠ 0)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hW : ∀ e i v, ρ e (zC i : M) v = (α * (β : ℂ) ^ (e i).val) • v) :
    (∀ g : M, (centralWordTest zC (fullWordWeight m) : M) * g =
      g * (centralWordTest zC (fullWordWeight m) : M)) ∧
    Function.Injective (geometricWordScalar α β (fullWordWeight m)) ∧
    (∀ e v, ρ e (centralWordTest zC (fullWordWeight m) : M) v =
      geometricWordScalar α β (fullWordWeight m) e • v) ∧
    (∀ k e v, ρ e (centralWordTest zC (singletonWordWeight m k) : M) v =
      geometricWordScalar α β (singletonWordWeight m k) e • v) ∧
    (∀ k (hk : k + 1 < m) e, geometricWordScalar α β (singletonWordWeight m k)
      (e * adjacentSwap k hk) = geometricWordScalar α β (singletonWordWeight m k) e) ∧
    (∀ k (hk : k + 1 < m) e e', geometricWordScalar α β (singletonWordWeight m k) e =
      geometricWordScalar α β (singletonWordWeight m k) e' →
        e' = e ∨ e' = e * adjacentSwap k hk) :=
  ⟨fun g => (Subgroup.mem_center_iff.mp (centralWordTest zC (fullWordWeight m)).property g).symm,
    geometricWordScalar_fullWordWeight_injective hα hβ₀ hβ₁,
    fun e v => centralWordTest_action (ρ e) zC (fullWordWeight m) _ (hW e) v,
    fun k e v => centralWordTest_action (ρ e) zC (singletonWordWeight m k) _ (hW e) v,
    fun _ hk e => geometricWordScalar_singletonWordWeight_swap hk α β e,
    fun _ hk _ _ h => geometricWordScalar_singletonWordWeight_eq hk hα hβ₀ hβ₁ h⟩

end Langlands.KazhdanPatterson
