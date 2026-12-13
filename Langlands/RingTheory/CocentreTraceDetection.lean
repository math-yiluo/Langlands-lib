import Langlands.RingTheory.CocentrePowerQuotient
import Langlands.RingTheory.CapelliTrace
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Find

/-! # Matrix traces and powers in the cocentre -/

noncomputable section

namespace Langlands.TwistedCocentre

open Function Matrix

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {m d p : ℕ}

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace of a representation as a function of the cocentre class. -/
def matrixTrace (φ : A →ₐ[K] Matrix ι ι K) : TwistedCocentre A id →+ K :=
  lift id ((traceAddMonoidHom ι K).comp φ.toRingHom.toAddMonoidHom) (fun x y => by
    change (φ (x * y)).trace = (φ (y * x)).trace
    rw [map_mul, map_mul, trace_mul_comm])

@[simp] theorem matrixTrace_mk (φ : A →ₐ[K] Matrix ι ι K) (a : A) :
    matrixTrace φ (mk id a) = (φ a).trace := rfl

/-- A representative of the cocentre class of a matrix. -/
theorem mk_eq_single_trace (M : Matrix ι ι K) (a : ι) :
    mk id M = mk id (single a a M.trace) := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => rw [mk_add, hx, hy, trace_add, single_add, mk_add]
  | h_std_basis i j x =>
    have he := mk_mul_comm id (single i a x) (single a j (1 : K))
    simp only [id_eq, single_mul_single_same, mul_one] at he
    by_cases h : j = i
    · subst j; simpa [single_mul_single_same] using he
    · rw [trace_single_eq_of_ne i j x (Ne.symm h), single_zero, he, single_mul_single_of_ne _ _ _ _ h]

theorem trace_pow_prime_pow_eq_zero [hp : Fact p.Prime] [CharP K p]
    (M : Matrix ι ι K) (hM : M.trace = 0) (n : ℕ) : (M ^ p ^ n).trace = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl => simp [trace]
  | inr h =>
    have he := mk_eq_single_trace M h.some
    rw [hM, single_zero, mk_zero] at he
    have hz : mk id (M ^ p ^ n) = 0 := by
      rw [← iterate_frobenius_mk, he, Function.iterate_fixed (map_zero _)]
    exact (congrArg (matrixTrace (AlgHom.id K (Matrix ι ι K))) hz).trans (map_zero _)

end Trace

/-- In a surjective matrix representation the multiplier obtained by rotating
the Capelli variation acts by a scalar. -/
theorem map_multiplier_eq_smul {n : ℕ} (l r x : Fin n → A) (t : A)
    (ht : ∀ y : A, mk id (t * y) = mk id (∑ i, capelli K l r (update x i (y * x i))))
    (φ : A →ₐ[K] Matrix (Fin m) (Fin m) K) (hφ : Surjective φ) (hm : m * m ≤ n) :
    φ t = ((m : K) * (φ (capelli K l r x)).trace) • (1 : Matrix (Fin m) (Fin m) K) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  obtain ⟨y, rfl⟩ := hφ Y
  have he := congrArg (matrixTrace φ) (ht y)
  rw [matrixTrace_mk, matrixTrace_mk, map_capelli_variation φ (by simpa using hm),
    Fintype.card_fin, trace_smul, smul_eq_mul, map_mul] at he
  rw [he, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, mul_right_comm]

/-- Intersection of the kernels of the full matrix quotients up to size `d`. -/
def boundedMatrixKernel (K A : Type*) [Field K] [Ring A] [Algebra K A] (d : ℕ) : Ideal A where
  carrier := {a | ∀ m : ℕ, m ≤ d → ∀ φ : A →ₐ[K] Matrix (Fin m) (Fin m) K,
    Surjective φ → φ a = 0}
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := fun {a b} ha hb m hm φ hφ => by rw [map_add, ha m hm φ hφ, hb m hm φ hφ, add_zero]
  smul_mem' := fun c a ha m hm φ hφ => by rw [smul_eq_mul, map_mul, ha m hm φ hφ, mul_zero]

instance : (boundedMatrixKernel K A d).IsTwoSided where
  mul_mem_of_left := fun {a} b ha m hm φ hφ => by rw [map_mul, ha m hm φ hφ, zero_mul]

private theorem eq_of_ker_eq_bot (h : boundedMatrixKernel K A d = ⊥) {a b : A}
    (he : ∀ m : ℕ, m ≤ d → ∀ φ : A →ₐ[K] Matrix (Fin m) (Fin m) K,
      Surjective φ → φ a = φ b) : a = b := by
  have hmem : a - b ∈ boundedMatrixKernel K A d := fun m hm φ hφ => by
    rw [map_sub, he m hm φ hφ, sub_self]
  rw [h, Ideal.mem_bot, sub_eq_zero] at hmem
  exact hmem

private theorem exists_top_size [Nontrivial A] (h : boundedMatrixKernel K A d = ⊥) :
    ∃ m : ℕ, 0 < m ∧ m ≤ d ∧ (∃ φ : A →ₐ[K] Matrix (Fin m) (Fin m) K, Surjective φ) ∧
      boundedMatrixKernel K A m = ⊥ := by
  classical
  let P (n : ℕ) := ∃ φ : A →ₐ[K] Matrix (Fin n) (Fin n) K, Surjective φ
  obtain ⟨k, hk, hk0, hk'⟩ : ∃ k ≤ d, 0 < k ∧ P k := by
    by_contra! hno
    apply one_ne_zero (α := A)
    apply eq_of_ker_eq_bot h
    intro k hk φ hφ
    cases k with
    | zero => exact Subsingleton.elim _ _
    | succ k => exact False.elim (hno _ hk (Nat.succ_pos _) ⟨φ, hφ⟩)
  refine ⟨Nat.findGreatest P d, hk0.trans_le (Nat.le_findGreatest hk hk'),
    Nat.findGreatest_le _, Nat.findGreatest_spec hk hk', eq_bot_iff.mpr ?_⟩
  intro x hx
  rw [← h]
  intro n hn φ hφ
  exact hx n (Nat.le_findGreatest hn (show P n from ⟨φ, hφ⟩)) φ hφ

private theorem exists_capelli_trace_one (hm : 0 < m)
    (φ : A →ₐ[K] Matrix (Fin m) (Fin m) K) (hφ : Surjective φ) :
    ∃ l r x : Fin (m * m) → A, (φ (capelli K l r x)).trace = 1 := by
  obtain ⟨l, r, x, he⟩ := exists_capelli_eq_single K (Nat.mul_pos hm hm).ne'
    (finProdFinEquiv (m := m) (n := m)).symm.toEmbedding ⟨0, hm⟩
  choose v hv using hφ
  have hcomp (z : Fin (m * m) → Matrix (Fin m) (Fin m) K) : φ ∘ v ∘ z = z := funext fun _ => hv _
  refine ⟨v ∘ l, v ∘ r, v ∘ x, ?_⟩
  rw [map_capelli, hcomp, hcomp, hcomp, he, trace_single_eq_same]

variable [hp : Fact p.Prime] [CharP K p]

private theorem trace_cancel_factor {t b a : A} (n : ℕ)
    (he : mk id (a ^ p ^ n) = mk id (t * b)) (φ : A →ₐ[K] Matrix (Fin m) (Fin m) K)
    (ha : (φ a).trace = 0) (c : K) (ht : φ t = c • 1) :
    (φ (t ^ (p - 1) * b ^ p)).trace = 0 := by
  have h := congrArg (matrixTrace φ) he.symm
  rw [matrixTrace_mk, matrixTrace_mk, map_pow, trace_pow_prime_pow_eq_zero _ ha,
    map_mul, ht, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul] at h
  rw [map_mul, map_pow, map_pow, ht, smul_pow, one_pow, smul_mul_assoc, one_mul,
    trace_smul, smul_eq_mul]
  rcases mul_eq_zero.mp h with hc | hb
  · rw [hc, zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne', zero_mul]
  · have hz := trace_pow_prime_pow_eq_zero (p := p) (φ b) hb 1
    rw [pow_one] at hz
    rw [hz, mul_zero]

private theorem not_minimal_of_trace_zero [Nontrivial A] (hd : d < p)
    (hker : boundedMatrixKernel K A d = ⊥) {a : A}
    (ha : ∀ k ≤ d, ∀ φ : A →ₐ[K] Matrix (Fin k) (Fin k) K, Surjective φ → (φ a).trace = 0)
    (h : IsMinimalPowerQuotient p a) : False := by
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨m, hm, hmd, ⟨ρ, hρ⟩, hsep⟩ := exists_top_size hker
  obtain ⟨l, r, x, hx⟩ := exists_capelli_trace_one hm ρ hρ
  obtain ⟨t, ht⟩ := exists_capelli_multiplier K l r x
  have ht0 : t ≠ 0 := by
    have he := map_multiplier_eq_smul l r x t ht ρ hρ le_rfl
    intro hz
    rw [hz, map_zero, hx, mul_one] at he
    have hne : (m : K) ≠ 0 := fun hzero =>
      (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff K p m).mp hzero)).not_gt (hmd.trans_lt hd)
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact (smul_ne_zero hne one_ne_zero) he.symm
  have hc (z : A) : z * t = t * z := by
    apply eq_of_ker_eq_bot hsep
    intro k hk φ hφ
    rw [map_mul, map_mul, map_multiplier_eq_smul l r x t ht φ hφ (Nat.mul_le_mul hk hk),
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  obtain ⟨n, b, he⟩ := h.exists_mul t ht0 hc
  let y := t ^ (p - 1) * b ^ p
  have hy : ∑ i, capelli K l r (update x i (y * x i)) = 0 := by
    apply eq_of_ker_eq_bot hsep
    intro k hk φ hφ
    have hz : (φ y).trace = 0 := trace_cancel_factor n he φ (ha k (hk.trans hmd) φ hφ) _
      (map_multiplier_eq_smul l r x t ht φ hφ (Nat.mul_le_mul hk hk))
    rw [map_capelli_variation φ (by simpa using Nat.mul_le_mul hk hk), hz,
      mul_zero, zero_smul, map_zero]
  have hpow : (t * b) ^ p = t * y := by
    rw [Commute.mul_pow (show Commute t b from (hc b).symm)]
    dsimp [y]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.pos]
  apply h.1 (n + 1)
  rw [pow_succ, pow_mul, ← frobenius_mk, he, frobenius_mk, hpow, ht, hy, mk_zero]

/-- If all nontrivial quotients have nil intersection of their bounded matrix
kernels, vanishing of the corresponding traces forces an iterated Frobenius
to kill the class. -/
theorem exists_pow_mk_eq_zero_of_trace_eq_zero (hd : d < p)
    (hker : ∀ (I : Ideal A) [I.IsTwoSided], I ≠ ⊤ →
      ∀ z ∈ boundedMatrixKernel K (A ⧸ I) d, IsNilpotent z)
    (a : A) (ha : ∀ m ≤ d, ∀ φ : A →ₐ[K] Matrix (Fin m) (Fin m) K,
      Surjective φ → (φ a).trace = 0) : ∃ n : ℕ, mk id (a ^ p ^ n) = 0 := by
  by_contra! h
  obtain ⟨I, hI, hne, hmin⟩ := exists_minimalPowerQuotient p h
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : CharP (A ⧸ I) p := charP_of_injective_algebraMap (algebraMap K (A ⧸ I)).injective p
  apply not_minimal_of_trace_zero hd (hmin.eq_bot_of_nil _ (hker I hne)) _ hmin
  intro m hm φ hφ
  exact ha m hm (φ.comp (Ideal.Quotient.mkₐ K I)) (hφ.comp (Ideal.Quotient.mkₐ_surjective K I))

end Langlands.TwistedCocentre
