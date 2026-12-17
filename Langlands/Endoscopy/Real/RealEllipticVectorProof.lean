import Langlands.Endoscopy.Real.RealEllipticVectorStatement

/-! # Isotropic columns and the diagram permutation -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal

/-- If a column of an isometry is a diagram eigenvector, its eigenvalue is one. -/
theorem realEllipticVector : RealEllipticVectorStatement := by
  intro m Q hQ j z he
  by_contra hz
  have fixed (i : Index m) (hi : EllipticKernel.flip m i = i) : Q i j = 0 := by
    by_contra hne
    apply hz
    apply mul_left_cancel₀ hne
    rw [← he i, hi, mul_one]
  have hl (k : Fin m) : Q (.inl (some k)) j = 0 :=
    fixed _ (by simp [EllipticKernel.flip, Equiv.swap_apply_def])
  have hr (k : Fin m) : Q (.inr (some k)) j = 0 :=
    fixed _ (by simp [EllipticKernel.flip, Equiv.swap_apply_def])
  -- Only the two exchanged axes can contribute to the self-pairing.
  have hj : j.swap ≠ j := by cases j <;> simp
  have hiso := hQ j j
  simp [Fintype.sum_sum_type, hj, hl, hr] at hiso
  rw [mul_comm (Q (.inr none) j), ← two_mul] at hiso
  have hab := (mul_eq_zero.mp hiso).resolve_left two_ne_zero
  have hlast : Q (.inl none) j = 0 ∧ Q (.inr none) j = 0 := by
    rcases mul_eq_zero.mp hab with ha | hb
    · exact ⟨ha, by simpa [EllipticKernel.flip, ha] using he (.inl none)⟩
    · exact ⟨by simpa [EllipticKernel.flip, hb] using he (.inr none), hb⟩
  have hzero (i : Index m) : Q i j = 0 := by
    rcases i with (_ | k) | (_ | k)
    · exact hlast.1
    · exact hl k
    · exact hlast.2
    · exact hr k
  -- The column pairs to one with the opposite column.
  have hpair := hQ j j.swap
  simp [hzero] at hpair

end Langlands.Endoscopy.Real
