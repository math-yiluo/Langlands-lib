import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergPlane
import Langlands.Endoscopy.Classical.TitsMatrixProof

/-! # Multipliable support on the unitary diagonal Levi -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open ClassicalTits ClassicalWeight ClassicalAdjoint
open scoped Classical

variable {n : ℕ} {L : Levi .linear n} (ht : Twist.unitary.Fits L)
  (hl : Function.Injective L.level) {i j : Fin n}

local notation "ω" => fun a => restrict L (axis a)

include ht hl in
/-- The cocharacter taking opposite values at two reversed coordinates. -/
theorem test_mem (a : Fin n) : axis a - axis a.rev ∈ L.splitCenter := by
  constructor
  · funext b
    rw [ht.2, Pi.sub_apply, Pi.sub_apply, axis_apply, axis_apply, axis_apply, axis_apply, neg_sub]
    simp only [Fin.rev_eq_iff, Fin.rev_rev]
  · intro r hr
    obtain ⟨hp, hz⟩ := Finset.mem_filter.mp hr
    obtain ⟨⟨b,d⟩, hbd, rfl⟩ := Finset.mem_image.mp hp
    have h : b < d := (Finset.mem_filter.mp hbd).2
    simp only [axis, sub_dotProduct, single_dotProduct, one_mul, sub_eq_zero] at hz
    exact False.elim (h.ne (hl hz))

theorem axis_eval (a : Fin n) {y : Lattice n} (hy : y ∈ L.splitCenter) :
    ω a y = y a := by
  simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_left hy,
    axis, single_dotProduct, one_mul]

include ht in
theorem reversed_axis (a : Fin n) : ω a.rev = -ω a := by
  funext y
  by_cases hy : y ∈ L.splitCenter
  · rw [Pi.neg_apply, axis_eval _ hy, axis_eval _ hy]
    exact (congrFun hy.1 a.rev).symm.trans (by rw [ht.2, Fin.rev_rev])
  · simp [restrict, hy]

include ht in
theorem middle_axis (hj : j.rev = j) : ω j = 0 := by
  have h := reversed_axis ht j
  rw [hj] at h
  funext y
  have he := congrFun h y
  rw [Pi.neg_apply] at he
  exact show ω j y = 0 by omega

include ht hl in
theorem test_axis (hi : i ≠ i.rev) (a : Fin n) :
    ω a (axis i - axis i.rev) = if a = i then 1 else if a = i.rev then -1 else 0 := by
  rw [axis_eval _ (test_mem ht hl i), Pi.sub_apply, axis_apply, axis_apply]
  by_cases h : a = i
  · simp [h, hi]
  · rw [ite_eq_right h, ite_eq_right h]
    split <;> simp

include ht hl in
theorem axis_eq_zero (hj : j.rev = j) (a : Fin n) : ω a = 0 ↔ a = j := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ middle_axis ht hj⟩
  have ha : a = a.rev := by
    by_contra hn
    have he := test_axis ht hl hn a
    simp [h] at he
  rw [Fin.ext_iff, Fin.val_rev] at hj ha
  omega

include ht hl in
private theorem plane_support (hi : i ≠ i.rev) (hj : j.rev = j) (a b : Fin n) :
    ω a - ω b = ω i ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i.rev) := by
  constructor
  · intro he
    have h := congrFun he (axis i - axis i.rev)
    rw [Pi.sub_apply, test_axis ht hl hi, test_axis ht hl hi, test_axis ht hl hi,
      ite_eq_left rfl] at h
    by_cases ha : a = i
    · subst a
      exact Or.inl ⟨rfl, (axis_eq_zero ht hl hj b).mp (sub_eq_self.mp he)⟩
    have hb : b = i.rev := by
      by_contra hn
      rw [ite_eq_right ha, ite_eq_right hn] at h
      split_ifs at h <;> omega
    rw [hb, reversed_axis ht, sub_neg_eq_add] at he
    exact Or.inr ⟨(axis_eq_zero ht hl hj a).mp (add_eq_right.mp he), hb⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [middle_axis ht hj, reversed_axis ht]

include ht hl in
private theorem center_support (hi : i ≠ i.rev) (a b : Fin n) :
    ω a - ω b = ω i + ω i ↔ a = i ∧ b = i.rev := by
  constructor
  · intro he
    have h := congrFun he (axis i - axis i.rev)
    rw [Pi.sub_apply, Pi.add_apply, test_axis ht hl hi, test_axis ht hl hi,
      test_axis ht hl hi, ite_eq_left rfl] at h
    split_ifs at h <;> omega
  · rintro ⟨rfl,rfl⟩
    rw [reversed_axis ht, sub_neg_eq_add]

private theorem linear_weight (a : Fin (size .linear n)) :
    ClassicalAdjoint.weight .linear n a = axis (n := n) a := by
  unfold ClassicalAdjoint.weight
  exact dite_eq_left (show a.val < n from a.isLt)

/-- On the diagonal unitary Levi every nonfixed index gives a chain through
any reversal-fixed middle index. The weight is its restricted coordinate. -/
def diagonalChain (hi : i ≠ i.rev) (hj : j.rev = j) : WeightChain L (ω i) where
  i := i
  j := j
  k := i.rev
  rev := rfl
  mid := hj
  distinct := hi
  plane a b := by
    erw [linear_weight, linear_weight]
    exact plane_support ht hl hi hj a b
  center a b := by
    erw [linear_weight, linear_weight]
    exact center_support ht hl hi a b

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
