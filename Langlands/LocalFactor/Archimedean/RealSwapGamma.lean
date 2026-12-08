import Langlands.LocalFactor.Archimedean.GammaSimplePoles

/-! # Reciprocal Gamma products for real block refinement -/

noncomputable section

namespace Langlands.LocalFactor.Archimedean.RealSwapGamma

open Complex

/-- The real character Gamma factor in the normalization of a swap. -/
def realStep (z : ℂ) : ℂ := Gammaℝ (z + 1) / Gammaℝ z

/-- The product of the two opposite character Gamma factors. -/
def realPair (p : Fin 2) (z : ℂ) : ℂ :=
  realStep (z + (p.val : ℂ)) * realStep (-z + (p.val : ℂ))

/-- The product of the two opposite induced-block Gamma factors. -/
def inducedPair (k : ℕ) (z : ℂ) : ℂ :=
  ((z + (k : ℂ) / 2) / (2 * (Real.pi : ℂ))) *
    ((-z + (k : ℂ) / 2) / (2 * (Real.pi : ℂ)))

private def H (z : ℂ) : ℂ := 2 * (Real.pi : ℂ) / z * realPair 0 z

private theorem gammaReal_ne_zero_of_im_ne {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  apply hz
  rw [hn]
  simp

private theorem ne_zero_of_im_ne {z : ℂ} (hz : z.im ≠ 0) : z ≠ 0 := by
  intro h
  exact hz (by rw [h, zero_im])

private theorem two_pi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem H_succ_mul (z : ℂ) (hz : z.im ≠ 0) : H (z + 1) * H z = -1 := by
  have hz₀ := ne_zero_of_im_ne hz
  have hz₁ : z + 1 ≠ 0 := ne_zero_of_im_ne (by simpa only [add_im, one_im, add_zero] using hz)
  have hz₂ : -z - 1 ≠ 0 :=
    ne_zero_of_im_ne (by simpa only [sub_im, neg_im, one_im, sub_zero, neg_ne_zero] using hz)
  have hg₀ := gammaReal_ne_zero_of_im_ne hz
  have hg₁ : Gammaℝ (z + 1) ≠ 0 :=
    gammaReal_ne_zero_of_im_ne (by simpa only [add_im, one_im, add_zero] using hz)
  have hg₂ : Gammaℝ (-z) ≠ 0 := gammaReal_ne_zero_of_im_ne (by simpa only [neg_im, neg_ne_zero] using hz)
  have hg₃ : Gammaℝ (-z - 1) ≠ 0 :=
    gammaReal_ne_zero_of_im_ne (by simpa only [sub_im, neg_im, one_im, sub_zero, neg_ne_zero] using hz)
  simp only [H, realPair, realStep, Fin.val_zero, Nat.cast_zero, add_zero]
  rw [show z + 1 + 1 = z + 2 by ring, show -(z + 1) + 1 = -z by ring,
    show -(z + 1) = -z - 1 by ring, Gammaℝ_add_two hz₀,
    show -z + 1 = (-z - 1) + 2 by ring, Gammaℝ_add_two hz₂]
  field_simp [hz₀, hz₁, hg₀, hg₁, hg₂, hg₃]
  ring

private theorem H_add_two (z : ℂ) (hz : z.im ≠ 0) : H (z + 2) = H z := by
  have h₀ := H_succ_mul z hz
  have h₁ := H_succ_mul (z + 1) (by simpa only [add_im, one_im, add_zero] using hz)
  have h : H (z + 1) ≠ 0 := by
    intro he
    rw [he, zero_mul] at h₀
    exact one_ne_zero (neg_eq_zero.mp h₀.symm)
  apply mul_right_cancel₀ h
  rw [show z + 2 = z + 1 + 1 by ring, h₁, mul_comm, h₀]

private theorem H_add_twice_nat (z : ℂ) (hz : z.im ≠ 0) (m : ℕ) : H (z + 2 * m) = H z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (z + 2 * (m : ℂ)).im ≠ 0 := by
      simpa only [add_im, mul_im, natCast_im, im_ofNat, mul_zero, zero_mul, add_zero] using hz
    rw [show z + 2 * ((m + 1 : ℕ) : ℂ) = (z + 2 * m) + 2 by push_cast; ring, H_add_two _ h, ih]

private theorem H_add_odd_mul (z : ℂ) (hz : z.im ≠ 0) (m : ℕ) :
    H (z + (2 * (m : ℂ) + 1)) * H z = -1 := by
  rw [show z + (2 * (m : ℂ) + 1) = z + 1 + 2 * m by ring,
    H_add_twice_nat _ (by simpa only [add_im, one_im, add_zero] using hz), H_succ_mul z hz]

private theorem realPair_eq (p : Fin 2) (z : ℂ) (hz : z.im ≠ 0) :
    realPair p z = z / (2 * (Real.pi : ℂ)) * H (z + (p.val : ℂ)) := by
  have hz₀ := ne_zero_of_im_ne hz
  fin_cases p
  · simp only [Nat.cast_zero, add_zero]
    change realPair 0 z = z / (2 * (Real.pi : ℂ)) * H z
    unfold H
    field_simp [hz₀, two_pi_ne_zero]
  · have hzn : -z ≠ 0 := neg_ne_zero.mpr hz₀
    have hz₁ : z + 1 ≠ 0 := ne_zero_of_im_ne (by simpa only [add_im, one_im, add_zero] using hz)
    have hz₂ : -z - 1 ≠ 0 :=
      ne_zero_of_im_ne (by simpa only [sub_im, neg_im, one_im, sub_zero, neg_ne_zero] using hz)
    have hgp : Gammaℝ (z + 1) ≠ 0 :=
      gammaReal_ne_zero_of_im_ne (by simpa only [add_im, one_im, add_zero] using hz)
    have hgn : Gammaℝ (-z - 1) ≠ 0 :=
      gammaReal_ne_zero_of_im_ne (by simpa only [sub_im, neg_im, one_im, sub_zero, neg_ne_zero] using hz)
    simp only [Nat.cast_one, H, realPair, realStep, Fin.val_zero, Nat.cast_zero, add_zero]
    rw [show -(z + 1) = -z - 1 by ring, show -z - 1 + 1 = -z by ring,
      show -z + 1 + 1 = -z + 2 by ring, Gammaℝ_add_two hzn,
      show -z + 1 = (-z - 1) + 2 by ring, Gammaℝ_add_two hz₂]
    field_simp [hz₁, hz₂, hgp, hgn, two_pi_ne_zero]
    ring

/-- A character crossing against the two positions of an induced block has
the same opposite Gamma product as the coarse crossing. -/
theorem realPair_mul_of_induced (k : ℕ) (hk : 0 < k) (p q : Fin 2)
    (hpq : (k + p.val + q.val) % 2 = 1) (z : ℂ) (hz : z.im ≠ 0) :
    realPair p (z + (k : ℂ) / 2) * realPair q (z - (k : ℂ) / 2) = inducedPair k z := by
  have hhalf : ((k : ℂ) / 2).im = 0 := by simp
  rw [realPair_eq p _ (by simpa only [add_im, hhalf, add_zero] using hz),
    realPair_eq q _ (by simpa only [sub_im, hhalf, sub_zero] using hz)]
  let w := z - (k : ℂ) / 2 + (q.val : ℂ)
  have hw : w.im ≠ 0 := by simpa only [w, add_im, sub_im, hhalf, natCast_im, sub_zero, add_zero] using hz
  let m := (k + p.val - q.val) / 2
  have hmq : k + p.val = q.val + (2 * m + 1) := by
    have hq := q.isLt
    dsimp only [m]
    omega
  have hm : z + (k : ℂ) / 2 + (p.val : ℂ) = w + (2 * (m : ℂ) + 1) := by
    have hmC := congrArg (fun n : ℕ => (n : ℂ)) hmq
    push_cast at hmC
    dsimp only [w]
    linear_combination hmC
  rw [hm, show z - (k : ℂ) / 2 + (q.val : ℂ) = w from rfl, mul_mul_mul_comm,
    H_add_odd_mul w hw m, inducedPair]
  ring

private theorem crossing_parity (k : ℕ) (p q a : Fin 2)
    (hpq : (k + p.val + q.val) % 2 = 1) :
    (k + (p + a).val + (q + a).val) % 2 = 1 := by
  simp only [Fin.val_add]
  omega

/-- Opposite Gamma products for the four character crossings between two
induced blocks combine into the two coarse induced tensor factors. -/
theorem realPair_tensor_of_induced (m n : ℕ) (hm : 0 < m) (p q a b : Fin 2)
    (hpq : (m + p.val + q.val) % 2 = 1) (z : ℂ) (hz : z.im ≠ 0) :
    (realPair (p + a) (z + (n : ℂ) / 2 + (m : ℂ) / 2) *
      realPair (q + a) (z + (n : ℂ) / 2 - (m : ℂ) / 2)) *
    (realPair (p + b) (z - (n : ℂ) / 2 + (m : ℂ) / 2) *
      realPair (q + b) (z - (n : ℂ) / 2 - (m : ℂ) / 2)) =
    inducedPair (m + n) z * inducedPair ((m : ℤ) - n).natAbs z := by
  have hr : ((n : ℂ) / 2).im = 0 := by simp
  rw [realPair_mul_of_induced m hm (p + a) (q + a) (crossing_parity m p q a hpq) _
      (by simpa only [add_im, hr, add_zero] using hz),
    realPair_mul_of_induced m hm (p + b) (q + b) (crossing_parity m p q b hpq) _
      (by simpa only [sub_im, hr, sub_zero] using hz)]
  rw [inducedPair, inducedPair, inducedPair, inducedPair]
  simp only [Nat.cast_add]
  by_cases h : n ≤ m
  · have h' : (0 : ℤ) ≤ (m : ℤ) - n := by omega
    have habs : (((m : ℤ) - n).natAbs : ℂ) = (m : ℂ) - n := by
      exact_mod_cast (show (((m : ℤ) - n).natAbs : ℤ) = (m : ℤ) - n by
        rw [Int.natCast_natAbs, abs_of_nonneg h'])
    rw [habs]
    ring
  · have h' : (m : ℤ) - n < 0 := by omega
    have hInt : (((m : ℤ) - n).natAbs : ℤ) = -((m : ℤ) - n) := by
      rw [Int.natCast_natAbs, abs_of_neg h']
    have habs : (((m : ℤ) - n).natAbs : ℂ) = -((m : ℂ) - n) := by
      simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_sub] using
        congrArg (fun w : ℤ => (w : ℂ)) hInt
    rw [habs]
    ring

/-- Opposite real Gamma quotients multiply under the character refinements
of a mixed pair and a pair of induced blocks. -/
def RealSwapGammaProductStatement : Prop :=
  (∀ (k : ℕ), 0 < k → ∀ (p q : Fin 2), (k + p.val + q.val) % 2 = 1 →
    ∀ z : ℂ, z.im ≠ 0 →
      realPair p (z + (k : ℂ) / 2) * realPair q (z - (k : ℂ) / 2) = inducedPair k z) ∧
  (∀ (m n : ℕ), 0 < m → ∀ (p q a b : Fin 2), (m + p.val + q.val) % 2 = 1 →
    ∀ z : ℂ, z.im ≠ 0 →
      (realPair (p + a) (z + (n : ℂ) / 2 + (m : ℂ) / 2) *
        realPair (q + a) (z + (n : ℂ) / 2 - (m : ℂ) / 2)) *
      (realPair (p + b) (z - (n : ℂ) / 2 + (m : ℂ) / 2) *
        realPair (q + b) (z - (n : ℂ) / 2 - (m : ℂ) / 2)) =
      inducedPair (m + n) z * inducedPair ((m : ℤ) - n).natAbs z)

theorem realSwapGammaProduct : RealSwapGammaProductStatement :=
  ⟨realPair_mul_of_induced, realPair_tensor_of_induced⟩

end Langlands.LocalFactor.Archimedean.RealSwapGamma
