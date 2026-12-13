import Langlands.RingTheory.TwistedCocentre
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.Fin

/-! # Cyclic sums and Frobenius on the additive cocentre -/

noncomputable section

namespace Langlands

open Finset
open Fin.NatCast in

/-- Rotation-invariant sums on words of prime length reduce to constant words
when the prime annihilates the target. -/
theorem sum_cyclic_eq_sum_constant {p : ℕ} [hp : Fact p.Prime]
    {α M : Type*} [Fintype α] [AddCommGroup M] (hM : ∀ a : M, p • a = 0)
    (f : (Fin p → α) → M) (hf : ∀ w, f (w ∘ finRotate p) = f w) :
    ∑ w, f w = ∑ a, f (fun _ => a) := by
  classical
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let rot (w : Fin p → α) := w ∘ finRotate p
  let S := univ.filter (fun w => rot w ≠ w)
  have hrot (w : Fin p → α) (n : ℕ) (i : Fin p) : rot^[n] w i = w (i + (n : Fin p)) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      change rot^[n] w (finRotate p i) = _
      rw [ih, finRotate_apply, add_assoc, add_comm (1 : Fin p)]
  have hfix (w : Fin p → α) (hw : rot w = w) : w = fun _ => w 0 := by
    funext i
    have he := hrot w i.val 0
    rw [Function.iterate_fixed hw, zero_add, Fin.cast_val_eq_self] at he
    exact he.symm
  have hzero : ∑ w ∈ S, f w = 0 := by
    rw [← sum_fiberwise_of_maps_to' (s := S) (t := S.image f) (g := f)
      (fun _ h => mem_image_of_mem f h) (fun z => z)]
    apply sum_eq_zero
    intro y _
    let T := S.filter (fun w => f w = y)
    let g : Function.End T := fun w => ⟨rot w.val, by
      obtain ⟨hw, hy⟩ := mem_filter.mp w.property
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (hf _).trans hy⟩
      intro he
      exact (mem_filter.mp hw).2 (funext fun i => by
        obtain ⟨j, rfl⟩ := (finRotate p).surjective i
        exact congrFun he j)⟩
    have hpow : g ^ p ^ 1 = 1 := by
      rw [pow_one]
      funext w
      apply Subtype.ext
      have aux (n : ℕ) : ((g ^ n) w).val = rot^[n] w.val := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Function.iterate_succ_apply', ← ih]
          rfl
      rw [aux]
      funext i
      simp [hrot]
      rfl
    have : IsEmpty (Function.fixedPoints g) := ⟨fun w =>
      (mem_filter.mp (mem_filter.mp w.val.property).1).2 (congrArg Subtype.val w.property)⟩
    have hcard := Equiv.Perm.card_fixedPoints_modEq hpow
    rw [Fintype.card_coe, Fintype.card_eq_zero] at hcard
    obtain ⟨m, hm⟩ := Nat.modEq_zero_iff_dvd.mp hcard
    rw [sum_const, hm, mul_comm, mul_smul, hM, smul_zero]
  rw [← sum_filter_add_sum_filter_not univ (fun w => rot w ≠ w) f, hzero, zero_add]
  symm
  refine sum_bij' (fun a _ => fun _ => a) (fun w _ => w 0)
    (fun a _ => mem_filter.mpr ⟨mem_univ _, not_not.mpr rfl⟩) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun w hw => (hfix w (not_not.mp (mem_filter.mp hw).2)).symm)
    (fun _ _ => rfl)

namespace TwistedCocentre

variable {R : Type*} [Ring R]

private theorem pow_sum_words {α : Type*} [Fintype α] (f : α → R) (n : ℕ) :
    (∑ a, f a) ^ n = ∑ w : Fin n → α, (List.ofFn (f ∘ w)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, sum_mul]
    simp_rw [mul_sum]
    rw [← Fintype.sum_prod_type (fun x : α × (Fin n → α) =>
      f x.1 * (List.ofFn (f ∘ x.2)).prod)]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => α)) _ _ ?_
    rintro ⟨a, w⟩
    change f a * _ = (List.ofFn (f ∘ Fin.cons a w)).prod
    simp [List.ofFn_succ, Function.comp_def]

private theorem mk_rotate {n : ℕ} (w : Fin n → R) :
    mk id (List.ofFn (w ∘ finRotate n)).prod = mk id (List.ofFn w).prod := by
  cases n with
  | zero => simp
  | succ n =>
    have he (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [List.ofFn_succ', List.ofFn_succ (f := w)]
    simp only [Function.comp_apply, he, finRotate_last, List.concat_eq_append,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    exact mk_mul_comm id _ (w 0)

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- Prime powers distribute over finite sums modulo commutators. -/
theorem mk_sum_pow {α : Type*} [Fintype α] (f : α → R) :
    mk id ((∑ a, f a) ^ p) = ∑ a, mk id (f a ^ p) := by
  have hM (x : TwistedCocentre R id) : p • x = 0 := by
    obtain ⟨a, rfl⟩ := mk_surjective id x
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, mk_zero]
  rw [pow_sum_words, mk_sum, sum_cyclic_eq_sum_constant hM _ (fun w => mk_rotate (f ∘ w))]
  simp [Function.comp_def, List.ofFn_const]

theorem mk_add_pow (a b : R) : mk id ((a + b) ^ p) = mk id (a ^ p) + mk id (b ^ p) := by
  simpa [Fintype.sum_bool] using mk_sum_pow p (fun i : Bool => if i then a else b)

/-- Frobenius on the additive cocentre in prime characteristic. -/
def frobenius : TwistedCocentre R id →+ TwistedCocentre R id :=
  lift id {
    toFun := fun a => mk id (a ^ p)
    map_zero' := by rw [zero_pow hp.out.ne_zero, mk_zero]
    map_add' := mk_add_pow p } (by
      intro a b
      change mk id ((a * b) ^ p) = mk id ((b * a) ^ p)
      cases p with
      | zero => simp
      | succ n =>
        rw [pow_succ, ← mul_assoc, mul_pow_mul, pow_succ' (b * a), mul_assoc b a]
        exact mk_mul_comm id (a * (b * a) ^ n) b)

@[simp] theorem frobenius_mk (a : R) : frobenius p (mk id a) = mk id (a ^ p) := rfl

theorem iterate_frobenius_mk (n : ℕ) (a : R) :
    (frobenius p)^[n] (mk id a) = mk id (a ^ p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frobenius_mk, pow_succ, pow_mul]

end TwistedCocentre
end Langlands
