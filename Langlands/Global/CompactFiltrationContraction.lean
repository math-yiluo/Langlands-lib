import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.NoncommRing

/-! # Strict contractions on compact additive filtrations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set

namespace Langlands.Global.WeilSiegel

section Additive
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- A descending sequence of compact additive subgroups with trivial intersection. -/
structure IsSeparatedCompactFiltration (J : ℕ → AddSubgroup G) : Prop where
  compact : ∀ n, IsCompact (J n : Set G)
  step : ∀ n, J (n+1) ≤ J n
  separated : ∀ x, (∀ n, x ∈ J n) → x = 0

namespace IsSeparatedCompactFiltration

variable [T2Space G] [IsTopologicalAddGroup G] {J : ℕ → AddSubgroup G}
    (h : IsSeparatedCompactFiltration J)
include h

/-- A map which improves the precision of differences has a unique fixed point. -/
theorem fixedPoint (f : G → G) (hf : Continuous f) (h0 : MapsTo f (J 0) (J 0))
    (hs : ∀ n, ∀ x ∈ J 0, ∀ y ∈ J 0, x - y ∈ J n → f x - f y ∈ J (n+1)) :
    ∃! x, x ∈ J 0 ∧ f x = x := by
  let S := fun n : ℕ => (J 0 : Set G) ∩ (fun x => f x - x) ⁻¹' (J n : Set G)
  have hc (n : ℕ) : IsClosed (S n) :=
    (h.compact 0).isClosed.inter ((h.compact n).isClosed.preimage (hf.sub continuous_id))
  have hd (n : ℕ) : S (n+1) ⊆ S n := fun _ hx => ⟨hx.1,h.step n hx.2⟩
  have hn (n : ℕ) : (S n).Nonempty := by
    induction n with
    | zero =>
      exact ⟨0, (J 0).zero_mem, (J 0).sub_mem (h0 (J 0).zero_mem) (J 0).zero_mem⟩
    | succ n ih =>
      obtain ⟨x,hx,hfx⟩ := ih
      exact ⟨f x,h0 hx,hs n (f x) (h0 hx) x hx hfx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hd hn
    ((h.compact 0).of_isClosed_subset (hc 0) inter_subset_left) hc
  have hm := mem_iInter.mp hx
  have he := sub_eq_zero.mp (h.separated (f x - x) fun n => (hm n).2)
  refine ⟨x,⟨(hm 0).1,he⟩,?_⟩
  rintro y ⟨hy,hey⟩
  apply sub_eq_zero.mp
  apply h.separated
  intro n
  induction n with
  | zero => exact (J 0).sub_mem hy (hm 0).1
  | succ n ih => simpa only [hey,he] using hs n y hy x (hm 0).1 ih

/-- Adding a strictly contracting correction with values in the first subgroup
permutes any larger additive subgroup. -/
theorem bijOn_add {I : AddSubgroup G} (hi : J 0 ≤ I) (f : G → G) (hf : Continuous f)
    (h0 : MapsTo f I (J 0))
    (hs : ∀ n, ∀ x ∈ I, ∀ y ∈ I, x - y ∈ J n → f x - f y ∈ J (n+1)) :
    BijOn (fun x => x + f x) I I := by
  refine ⟨fun x hx => I.add_mem hx (hi (h0 hx)),?_,?_⟩
  · intro x hx y hy he
    have he' : x - y = -(f x - f y) := by
      rw [neg_sub, sub_eq_sub_iff_add_eq_add]
      exact he.trans (add_comm _ _)
    apply sub_eq_zero.mp
    apply h.separated
    intro n
    induction n with
    | zero => rw [he']; exact (J 0).neg_mem ((J 0).sub_mem (h0 hx) (h0 hy))
    | succ n ih => rw [he']; exact (J _).neg_mem (hs n x hx y hy ih)
  · intro y hy
    obtain ⟨z,hz,_⟩ := h.fixedPoint (fun z => -f (y + z))
      (hf.comp (continuous_const.add continuous_id)).neg
      (fun _ hz => (J 0).neg_mem (h0 (I.add_mem hy (hi hz)))) (by
        intro n x hx z hz hdiff
        rw [← neg_sub_neg, neg_neg, neg_neg]
        apply hs n _ (I.add_mem hy (hi hz)) _ (I.add_mem hy (hi hx))
        rw [add_sub_add_left_eq_sub]
        exact (J n).neg_mem_iff.mp (by rwa [neg_sub]))
    refine ⟨y+z,I.add_mem hy (hi hz.1),?_⟩
    change y + z + f (y + z) = y
    rw [add_assoc, neg_eq_iff_eq_neg.mp hz.2, add_neg_cancel, add_zero]

end IsSeparatedCompactFiltration
end Additive

namespace IsSeparatedCompactFiltration

variable {D : Type*} [Ring D] [TopologicalSpace D] [T2Space D] [IsTopologicalRing D]
    {J : ℕ → AddSubgroup D} (h : IsSeparatedCompactFiltration J)
include h

/-- Inversion near a unit with controlled inverse correction, allowing a
noncommutative ring and a coefficient outside the additive filtration. -/
theorem exists_inv_correction (u : Dˣ) (w : D) (hw : w ∈ J 0)
    (hl : ∀ n, ∀ z ∈ J n, w * (↑u⁻¹ : D) * z ∈ J (n+1))
    (hr : ∀ n, ∀ z ∈ J n, z * (↑u⁻¹ : D) * w ∈ J (n+1)) :
    ∃ (v : Dˣ) (z : D), v.val = u.val + w ∧ z ∈ J 0 ∧
      (↑v⁻¹ : D) = (↑u⁻¹ : D) + (↑u⁻¹ : D) * z * (↑u⁻¹ : D) := by
  let b := (↑u⁻¹ : D)
  obtain ⟨z,⟨hz,he⟩,_⟩ := h.fixedPoint (fun z => -w - w * b * z)
    (by fun_prop) (fun z hz => (J 0).sub_mem ((J 0).neg_mem hw) (h.step 0 (hl 0 z hz))) (by
      intro n x _ y _ hxy
      rw [sub_sub_sub_cancel_left, ← mul_sub, ← neg_sub x]
      rw [mul_neg]
      exact (J _).neg_mem (hl n _ hxy))
  obtain ⟨t,⟨_,ht⟩,_⟩ := h.fixedPoint (fun t => -w - t * b * w)
    (by fun_prop) (fun t ht => (J 0).sub_mem ((J 0).neg_mem hw) (h.step 0 (hr 0 t ht))) (by
      intro n x _ y _ hxy
      rw [sub_sub_sub_cancel_left, ← sub_mul, ← sub_mul, ← neg_sub x, neg_mul, neg_mul]
      exact (J _).neg_mem (hr n _ hxy))
  have hr' : (u.val + w) * (b + b*z*b) = 1 := by
    have h1 : u.val * b = 1 := u.mul_inv
    have he' : w + z + w * b * z = 0 := by
      rw [add_assoc, eq_sub_iff_add_eq.mp he.symm, add_neg_cancel]
    calc
      _ = u.val * b + (u.val * b) * z * b + (w*b + w*b*z*b) := by noncomm_ring
      _ = 1 + (w + z + w*b*z) * b := by rw [h1]; noncomm_ring
      _ = 1 := by rw [he', zero_mul, add_zero]
  have hl' : (b + b*t*b) * (u.val + w) = 1 := by
    have h1 : b * u.val = 1 := u.inv_mul
    have ht' : w + t + t * b * w = 0 := by
      rw [add_assoc, eq_sub_iff_add_eq.mp ht.symm, add_neg_cancel]
    calc
      _ = b * u.val + b * t * (b * u.val) + (b*w + b*t*b*w) := by noncomm_ring
      _ = 1 + b * (w + t + t*b*w) := by rw [h1]; noncomm_ring
      _ = 1 := by rw [ht', mul_zero, add_zero]
  rw [left_inv_eq_right_inv hl' hr'] at hl'
  exact ⟨⟨_,_,hr',hl'⟩,z,rfl,hz,rfl⟩

end IsSeparatedCompactFiltration
end Langlands.Global.WeilSiegel
