import Langlands.Endoscopy.Real.ProductRealSpectrum

/-! # Recovering signed weights from the standard character on the circle -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum}

/-- On the unit circle the character `z ↦ (z / conj z) ^ n` has exponent `2 * n`. -/
def circleWeight (n : ℤ) : Circle →* ℂ where
  toFun z := ((z ^ (2 * n) : Circle) : ℂ)
  map_one' := by simp
  map_mul' z w := by simp only [mul_zpow, Circle.coe_mul]

theorem circleWeight_independent : LinearIndependent ℂ (fun n => ⇑(circleWeight n)) := by
  have hi : Function.Injective circleWeight := by
    intro i j he
    have h : 2 * i = 2 * j := zpow_separate fun z => Circle.ext (DFunLike.congr_fun he z)
    omega
  exact (linearIndependent_monoidHom Circle ℂ).comp circleWeight hi

/-- Character of a diagonal standard parameter on the circle, including the
middle entry of an odd-dimensional standard representation. -/
def circleTrace (e : Index s → ℤ) (z : Circle) : ℂ :=
  ((s.NO % 2 : ℕ) : ℂ) + ∑ j, (circleWeight (e j) z + circleWeight (-e j) z)

private def multiplicities (e : Index s → ℤ) : ℤ →₀ ℂ :=
  ∑ j, (Finsupp.single (e j) 1 + Finsupp.single (-e j) 1)

private theorem multiplicities_eq {e f : Index s → ℤ} (h : circleTrace e = circleTrace f) :
    multiplicities e = multiplicities f := by
  apply circleWeight_independent
  funext z
  simp only [multiplicities, map_sum, map_add, Finsupp.linearCombination_single, one_smul,
    Finset.sum_apply, Pi.add_apply]
  exact add_left_cancel (congrFun h z)

private theorem mem_of_ne_zero {e : Index s → ℤ} {n : ℕ} (h : multiplicities e n ≠ 0) :
    ∃ j, (e j).natAbs = n := by
  by_contra! he
  apply h
  rw [multiplicities, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := he i
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> first | omega | simp

namespace Chamber
variable (C : Chamber s k)

private theorem weight_ne_zero (i : Index s) :
    multiplicities (fun j => (C.weight j : ℤ)) (C.weight i) ≠ 0 := by
  rw [multiplicities, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
    split <;> norm_num
  · intro j _ hj
    have hh := C.weight.injective.ne hj
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> first | omega | simp

theorem circleTrace_exponent (m : Move s) :
    circleTrace (C.exponent m) = circleTrace (fun i => (C.weight i : ℤ)) := by
  funext z
  rw [circleTrace, circleTrace, ← Equiv.sum_comp m.1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [exponent, Equiv.symm_apply_apply]
  split <;> simp [add_comm]

/-- Equality on the circle detects the signed permutation orbit, including
when the sorted list has one zero. -/
theorem circleTrace_iff (hx : Discrete D x k) (e : Index s → ℤ) :
    circleTrace e = circleTrace (fun i => (C.weight i : ℤ)) ↔ SignedSpectrum x e := by
  rw [C.signedSpectrum_iff hx]
  constructor
  · intro h
    have hex (i : Index s) : ∃ j, (e j).natAbs = C.weight i := by
      apply mem_of_ne_zero
      rw [multiplicities_eq h]
      exact C.weight_ne_zero i
    choose f hf using hex
    have hi : Function.Injective f := by
      intro i j he
      apply C.weight.injective
      rw [← hf i, ← hf j, he]
    let a := Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩
    refine ⟨(a,fun i => decide (e (a i) < 0)),funext fun i => ?_⟩
    obtain ⟨j,rfl⟩ := a.surjective i
    have he : (e (a j)).natAbs = C.weight j := hf j
    simp only [exponent, Equiv.symm_apply_apply, decide_eq_true_eq, ← he]
    split <;> omega
  · rintro ⟨m,rfl⟩
    exact C.circleTrace_exponent m

end Chamber
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
