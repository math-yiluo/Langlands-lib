import Langlands.Representation.RealReductive.ComplexSpinModule

/-!
# A highest weight vector of weight `ρ` in the spin module of `GL_n(ℂ)`

A family of pairwise anticommuting square-zero matrices has a common nonzero kernel vector. For the
Clifford operators `c(E_pq)`, `p < q`, of `𝔭_ℂ = 𝔤𝔩_n(ℂ)` (`cliffC`), every common kernel vector
`s` satisfies `σ(E_rt) s = 0` for `r < t` and `σ(E_rr) s = ((n - 1)/2 - r) s` for the spin action
`σ = spinC`. So `s` is a highest weight vector of weight `ρ`.
-/

noncomputable section

namespace Langlands.RealReductive.DiracGL

open Matrix Langlands.RealReductive.Dirac Langlands.RealReductive.DiracSpin

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- A finite family of pairwise anticommuting matrices with zero squares has a common nonzero
kernel vector. -/
theorem exists_common_kernel {N : ℕ} (hN : 0 < N) {ι : Type*} (F : Finset ι)
    (T : ι → Matrix (Fin N) (Fin N) ℂ)
    (hT : ∀ i ∈ F, ∀ j ∈ F, T i * T j + T j * T i = 0) :
    ∃ s : Fin N → ℂ, s ≠ 0 ∧ ∀ i ∈ F, T i *ᵥ s = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun h => ?_, by simp⟩
    have := congrFun h ⟨0, hN⟩
    simp at this
  | insert k F hk ih =>
    obtain ⟨s, hs0, hs⟩ := ih fun i hi j hj =>
      hT i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hsq : T k * T k = 0 := by
      have h := hT k (Finset.mem_insert_self k F) k (Finset.mem_insert_self k F)
      have : (2 : ℂ) • (T k * T k) = 0 := by rw [two_smul]; exact h
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      rw [smul_eq_zero] at this
      exact this.resolve_left h2
    by_cases hks : T k *ᵥ s = 0
    · refine ⟨s, hs0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hks
      · exact hs i hi
    · refine ⟨T k *ᵥ s, hks, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [mulVec_mulVec, hsq, zero_mulVec]
      · have hik := hT i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_self k F)
        have : T i * T k = -(T k * T i) := eq_neg_of_add_eq_zero_left hik
        rw [mulVec_mulVec, this, neg_mulVec, ← mulVec_mulVec, hs i hi, mulVec_zero, neg_zero]

/-- The Clifford operator of the matrix unit `E_pq`. -/
abbrev cU (p q : Fin n) := cliffC (n := n) (single p q 1)

theorem cU_anticomm (p q r t : Fin n) :
    cU p q * cU r t + cU r t * cU p q =
      (if q = r ∧ p = t then (-2 : ℂ) else 0) • 1 := by
  rw [cliffC_anticomm, trace_single_mul_single]
  split_ifs <;> simp

theorem cliffordDim_pos : 0 < cliffordDim (n * n) := Fintype.card_pos

/-- The upper Clifford operators have a common nonzero kernel vector. -/
theorem exists_spin_lowest :
    ∃ s : Fin (cliffordDim (n * n)) → ℂ, s ≠ 0 ∧ ∀ p q : Fin n, p < q → cU p q *ᵥ s = 0 := by
  classical
  obtain ⟨s, hs0, hs⟩ := exists_common_kernel cliffordDim_pos
    (Finset.univ.filter fun pq : Fin n × Fin n => pq.1 < pq.2) (fun pq => cU pq.1 pq.2) (by
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rw [cU_anticomm, ite_eq_right, zero_smul]
      rintro ⟨h1, h2⟩
      simp only [Fin.lt_def, Fin.ext_iff] at hi hj h1 h2
      omega)
  refine ⟨s, hs0, fun p q hpq => hs (p, q) ?_⟩
  simp [hpq]

/-! ## Change of basis to matrix units -/

theorem single_eq_smul (i j : Fin n) (c : ℂ) : single i j c = c • single i j (1 : ℂ) := by
  rw [smul_single, smul_eq_mul, mul_one]

/-- `∑_a x_a ⊗ x_a = ∑_{p,q} E_pq ⊗ E_qp` for the Hermitian frame. -/
theorem sum_frame_bilin {A : Type*} [AddCommGroup A] [Module ℂ A]
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A) :
    ∑ a, Φ (pFrameFin a) (pFrameFin a) = ∑ p, ∑ q, Φ (single p q 1) (single q p 1) := by
  have hexp : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, Φ X Y = ∑ i, ∑ j, X i j • Φ (single i j 1) Y := by
    intro X Y
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [single_eq_smul, map_smul, LinearMap.smul_apply]
  simp only [hexp (pFrameFin _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← map_smul, ← map_sum]
  congr 1
  have h := complex_expansion_p (single j i (1 : ℂ))
  rw [← sum_fin_pairs (fun X => trace (single j i (1 : ℂ) * X) • X)] at h
  simp only [trace_single_mul'] at h
  exact h

/-- The bilinear map `(U, V) ↦ c([Z, U]) c(V)`. -/
def spinBilin (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin (cliffordDim (n * n))) (Fin (cliffordDim (n * n))) ℂ :=
  LinearMap.mk₂ ℂ (fun U V => cliffC ⁅Z, U⁆ * cliffC V)
    (fun U U' V => by rw [lie_add, cliffC_add, Matrix.add_mul])
    (fun c U V => by rw [lie_smul, cliffC_smul, Matrix.smul_mul])
    (fun U V V' => by rw [cliffC_add, Matrix.mul_add])
    (fun c U V => by rw [cliffC_smul, Matrix.mul_smul])

/-- **`σ` in matrix units.** `σ(Z) = -¼ ∑_{p,q} c([Z, E_pq]) c(E_qp)`. -/
theorem spinC_eq_units (Z : Matrix (Fin n) (Fin n) ℂ) :
    spinC Z = (-(1 / 4 : ℂ)) •
      ∑ p, ∑ q, cliffC ⁅Z, single p q (1 : ℂ)⁆ * cliffC (single q p 1) := by
  have h1 : spinC Z = (-(1 / 4 : ℂ)) • ∑ a, cliffC ⁅Z, pFrameFin a⁆ * cliffC (pFrameFin a) := by
    unfold spinC
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cliffC_pFrameFin, cliffC, Finset.sum_mul]
    simp only [Matrix.smul_mul]
  rw [h1]
  congr 1
  exact sum_frame_bilin (spinBilin Z)

theorem lie_single_single (a b c d : Fin n) :
    ⁅single a b (1 : ℂ), single c d (1 : ℂ)⁆ =
      (if b = c then single a d (1 : ℂ) else 0) - (if d = a then single c b (1 : ℂ) else 0) := by
  rw [Ring.lie_def]
  congr 1
  · by_cases h : b = c
    · subst h; rw [single_mul_single_same, one_mul, ite_eq_left rfl]
    · rw [single_mul_single_of_ne (h := h), ite_eq_right h]
  · by_cases h : d = a
    · subst h; rw [single_mul_single_same, one_mul, ite_eq_left rfl]
    · rw [single_mul_single_of_ne (h := h), ite_eq_right h]

theorem cliffC_zero : cliffC (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simpa using cliffC_smul (n := n) 0 0

theorem cliffC_sub (Z W : Matrix (Fin n) (Fin n) ℂ) : cliffC (Z - W) = cliffC Z - cliffC W := by
  rw [sub_eq_add_neg, cliffC_add, ← neg_one_smul ℂ W, cliffC_smul, neg_one_smul, ← sub_eq_add_neg]

theorem cliffC_lie_units (a b c d : Fin n) :
    cliffC ⁅single a b (1 : ℂ), single c d (1 : ℂ)⁆ =
      (if b = c then cU a d else 0) - (if d = a then cU c b else 0) := by
  rw [lie_single_single, cliffC_sub]
  split_ifs <;> simp [cliffC_zero]

/-! ## The weight of the spin vector -/

theorem cU_mul_eq (a b c d : Fin n) :
    cU a b * cU c d = -(cU c d * cU a b) + (if b = c ∧ a = d then (-2 : ℂ) else 0) • 1 := by
  rw [← cU_anticomm]; abel

section Weight

variable {s : Fin (cliffordDim (n * n)) → ℂ} (hs : ∀ p q : Fin n, p < q → cU p q *ᵥ s = 0)
include hs

theorem pair_lt {p q : Fin n} (hpq : p < q) : (cU p q * cU q p) *ᵥ s = (-2 : ℂ) • s := by
  rw [cU_mul_eq, ite_eq_left ⟨rfl, rfl⟩, Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    hs p q hpq, Matrix.mulVec_zero, neg_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem pair_gt {p q : Fin n} (hqp : q < p) : (cU p q * cU q p) *ᵥ s = 0 := by
  rw [← Matrix.mulVec_mulVec, hs q p hqp, Matrix.mulVec_zero]

/-- `σ(E_rt) s = 0` for `r < t`. -/
theorem spinC_upper {r t : Fin n} (hrt : r < t) : spinC (single r t (1 : ℂ)) *ᵥ s = 0 := by
  rw [spinC_eq_units, Matrix.smul_mulVec]
  simp only [cliffC_lie_units, Matrix.sum_mulVec]
  have h1 : ∀ q : Fin n, (cU r q * cU q t) *ᵥ s = 0 := by
    intro q
    by_cases hq : q < t
    · rw [← Matrix.mulVec_mulVec, hs q t hq, Matrix.mulVec_zero]
    · have hrq : r < q := lt_of_lt_of_le hrt (not_lt.mp hq)
      rw [cU_mul_eq, ite_eq_right (fun h => absurd h.2 (ne_of_lt hrt)), zero_smul, add_zero,
        Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hs r q hrq, Matrix.mulVec_zero, neg_zero]
  have h2 : ∀ p : Fin n, (cU p t * cU r p) *ᵥ s = 0 := by
    intro p
    by_cases hp : r < p
    · rw [← Matrix.mulVec_mulVec, hs r p hp, Matrix.mulVec_zero]
    · have hpt : p < t := lt_of_le_of_lt (not_lt.mp hp) hrt
      rw [cU_mul_eq, ite_eq_right (fun h => absurd h.1 (ne_of_lt hrt).symm), zero_smul, add_zero,
        Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hs p t hpt, Matrix.mulVec_zero, neg_zero]
  have hsum : ∑ p, ∑ q, (((if t = p then cU r q else 0) - (if q = r then cU p t else 0)) *
      cU q p) *ᵥ s = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [Matrix.sub_mul, Matrix.sub_mulVec]
    by_cases htp : t = p <;> by_cases hqr : q = r
    · subst htp; subst hqr; rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2, sub_zero]
    · subst htp; rw [ite_eq_left rfl, ite_eq_right hqr, zero_mul, Matrix.zero_mulVec, h1, sub_zero]
    · subst hqr; rw [ite_eq_right htp, ite_eq_left rfl, zero_mul, Matrix.zero_mulVec, h2, sub_zero]
    · rw [ite_eq_right htp, ite_eq_right hqr, zero_mul, Matrix.zero_mulVec, sub_zero]
  rw [hsum, smul_zero]

omit hs in
theorem card_Ioi_cast (r : Fin n) : (((Finset.Ioi r).card : ℕ) : ℂ) = (n : ℂ) - 1 - (r : ℕ) := by
  rw [Fin.card_Ioi]
  have h := r.isLt
  rw [Nat.sub_sub, Nat.cast_sub (by omega : (1 + (r : ℕ)) ≤ n)]
  push_cast
  ring

omit hs in
theorem card_Iio_cast (r : Fin n) : (((Finset.Iio r).card : ℕ) : ℂ) = ((r : ℕ) : ℂ) := by
  rw [Fin.card_Iio]

/-- `σ(E_rr) s = ((n - 1)/2 - r) s`. -/
theorem spinC_diag (r : Fin n) :
    spinC (single r r (1 : ℂ)) *ᵥ s = (((n : ℂ) - 1) / 2 - ((r : ℕ) : ℂ)) • s := by
  classical
  rw [spinC_eq_units, Matrix.smul_mulVec]
  simp only [cliffC_lie_units, Matrix.sum_mulVec]
  set g := (cU r r * cU r r) *ᵥ s with hg
  have hterm : ∀ p q : Fin n, (((if r = p then cU r q else 0) - (if q = r then cU p r else 0)) *
      cU q p) *ᵥ s = (if r = p then (cU r q * cU q p) *ᵥ s else 0) -
        (if q = r then (cU p r * cU q p) *ᵥ s else 0) := by
    intro p q
    rw [Matrix.sub_mul, Matrix.sub_mulVec]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_sub_distrib]
  have hS1 : ∑ p, ∑ q, (if r = p then (cU r q * cU q p) *ᵥ s else 0) =
      ∑ q, (cU r q * cU q r) *ᵥ s := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hS2 : ∑ p, ∑ q, (if q = r then (cU p r * cU q p) *ᵥ s else 0) =
      ∑ p, (cU p r * cU r p) *ᵥ s := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  rw [hS1, hS2]
  have hA : ∀ q : Fin n, (cU r q * cU q r) *ᵥ s =
      (if r < q then (-2 : ℂ) • s else 0) + (if q = r then g else 0) := by
    intro q
    rcases lt_trichotomy r q with h | h | h
    · rw [pair_lt hs h, ite_eq_left h, ite_eq_right (ne_of_lt h).symm, add_zero]
    · subst h; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
    · rw [pair_gt hs h, ite_eq_right (not_lt.mpr h.le), ite_eq_right (ne_of_lt h), add_zero]
  have hB : ∀ p : Fin n, (cU p r * cU r p) *ᵥ s =
      (if p < r then (-2 : ℂ) • s else 0) + (if p = r then g else 0) := by
    intro p
    rcases lt_trichotomy p r with h | h | h
    · rw [pair_lt hs h, ite_eq_left h, ite_eq_right (ne_of_lt h), add_zero]
    · subst h; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
    · rw [pair_gt hs h, ite_eq_right (not_lt.mpr h.le), ite_eq_right (ne_of_lt h).symm, add_zero]
  simp only [hA, hB, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_lt_eq_Ioi,
    Finset.filter_gt_eq_Iio]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, card_Ioi_cast, card_Iio_cast]
  simp only [smul_smul, ← sub_smul, add_sub_add_right_eq_sub]
  congr 1
  ring

end Weight

end Langlands.RealReductive.DiracGL
