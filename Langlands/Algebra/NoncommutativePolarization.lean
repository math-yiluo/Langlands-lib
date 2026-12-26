import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange

/-! # Polarization in a noncommutative ring

For elements `x₀, …, x_{n-1}` of an arbitrary (noncommutative) ring, the sum of the ordered
products `x_{π 0} ⋯ x_{π (n-1)}` over all permutations `π` equals the alternating sum
`∑_T (-1)^{n - |T|} (∑_{i ∈ T} xᵢ)ⁿ` over all subsets `T`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.Polarization

open Finset

variable {R : Type*} [Ring R]

/-- A power of a finite sum in a noncommutative ring is the sum of the ordered products over all
maps `Fin n → T`. -/
theorem sum_pow_eq_sum_fun {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) (x : ι → R)
    (n : ℕ) :
    (∑ i ∈ T, x i) ^ n =
      ∑ f : Fin n → ι, if ∀ k, f k ∈ T then (List.ofFn fun k => x (f k)).prod else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => ι).sum_comp, Fintype.sum_prod_type,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ T)]
    have hT : (Finset.univ.filter fun i => i ∈ T) = T := by ext; simp
    have hnot : ∑ i ∈ Finset.univ.filter (fun i => i ∉ T), ∑ f : Fin n → ι,
        (if ∀ k, (Fin.consEquiv fun _ : Fin (n + 1) => ι) (i, f) k ∈ T then
          (List.ofFn fun k => x ((Fin.consEquiv fun _ : Fin (n + 1) => ι) (i, f) k)).prod
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun f _ => ?_
      refine if_neg fun h => ?_
      have := h 0
      simp only [Fin.consEquiv_apply, Fin.cons_zero] at this
      exact (Finset.mem_filter.mp hi).2 this
    rw [hnot, add_zero, hT]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons, hi, true_and]
    split_ifs <;> simp

/-- The alternating sum `∑_{T ⊇ image f} (-1)^{n - |T|}` is `1` for surjective `f` and `0`
otherwise. -/
theorem sum_supset_neg_one_pow (n : ℕ) (f : Fin n → Fin n) :
    (∑ T : Finset (Fin n), if ∀ k, f k ∈ T then (-1 : ℤ) ^ (n - T.card) else 0) =
      if Function.Surjective f then 1 else 0 := by
  classical
  have hcard : ∀ T : Finset (Fin n), n - T.card = Tᶜ.card := by
    intro T; rw [Finset.card_compl, Fintype.card_fin]
  simp_rw [hcard]
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    Function.Involutive.toPerm _ (compl_involutive (α := Finset (Fin n)))
  rw [← e.sum_comp (fun T => if ∀ k, f k ∈ T then (-1 : ℤ) ^ Tᶜ.card else 0)]
  simp only [e, Function.Involutive.coe_toPerm, compl_compl]
  have himage : ∀ V : Finset (Fin n), (∀ k, f k ∈ Vᶜ) ↔ V ∈ (Finset.univ.image f)ᶜ.powerset := by
    intro V
    simp only [Finset.mem_powerset]
    constructor
    · intro h a ha
      refine Finset.mem_compl.mpr fun hb => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_compl.mp (h k)) ha
    · intro h k
      refine Finset.mem_compl.mpr fun hk => ?_
      have := h hk
      exact (Finset.mem_compl.mp this) (Finset.mem_image_of_mem f (Finset.mem_univ k))
  simp_rw [himage]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_powerset_neg_one_pow_card]
  have hsurj : (Finset.univ.image f = Finset.univ) ↔ Function.Surjective f := by
    rw [Finset.eq_univ_iff_forall]
    constructor
    · intro h b
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (h b)
      exact ⟨a, ha⟩
    · intro h b
      obtain ⟨a, ha⟩ := h b
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
  simp only [Finset.compl_eq_empty_iff, hsurj]

/-- **Polarization identity** in a noncommutative ring: the sum of the ordered products over all
permutations is the alternating sum of the `n`-th powers of the partial sums. -/
theorem sum_perm_prod_eq (n : ℕ) (x : Fin n → R) :
    ∑ π : Equiv.Perm (Fin n), (List.ofFn fun k => x (π k)).prod =
      ∑ T : Finset (Fin n), (-1 : ℤ) ^ (n - T.card) • (∑ i ∈ T, x i) ^ n := by
  classical
  simp_rw [sum_pow_eq_sum_fun, Finset.smul_sum]
  rw [Finset.sum_comm]
  have key : ∀ f : Fin n → Fin n,
      (∑ T : Finset (Fin n), (-1 : ℤ) ^ (n - T.card) •
        (if ∀ k, f k ∈ T then (List.ofFn fun k => x (f k)).prod else 0)) =
      if Function.Surjective f then (List.ofFn fun k => x (f k)).prod else 0 := by
    intro f
    have h1 : ∀ T : Finset (Fin n), (-1 : ℤ) ^ (n - T.card) •
        (if ∀ k, f k ∈ T then (List.ofFn fun k => x (f k)).prod else 0) =
        (if ∀ k, f k ∈ T then (-1 : ℤ) ^ (n - T.card) else 0) •
          (List.ofFn fun k => x (f k)).prod := by
      intro T; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_smul, sum_supset_neg_one_pow]
    split_ifs <;> simp
  simp_rw [key]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun π => ⇑π)
    (fun f => if h : Function.Surjective f then
      Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr h, h⟩ else 1) ?_ ?_ ?_ ?_ ?_
  · intro π _
    simpa using π.surjective
  · intro _ _; exact Finset.mem_univ _
  · intro π _
    simp [π.surjective]
  · intro f hf
    have hs : Function.Surjective f := (Finset.mem_filter.mp hf).2
    simp only [hs, dite_true]
    rfl
  · intro π _; rfl

end Langlands.Algebra.Polarization
