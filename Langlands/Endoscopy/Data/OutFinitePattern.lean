import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! # Finite-order replacements preserving a finite pattern of eigenvalues -/

noncomputable section

open Filter Topology Real

namespace Langlands.Endoscopy.Data

namespace FinitePattern

private def period : ℂ := 2 * (π : ℂ) * Complex.I

private lemma period_ne : period ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private def phase (f : Module.Dual ℚ ℂ) (z : ℂ) := Complex.exp ((f z : ℂ) * period)

private lemma phase_one_iff (f : Module.Dual ℚ ℂ) (z : ℂ) :
    phase f z = 1 ↔ ∃ k : ℤ, f z = k := by
  rw [phase, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  change (f z : ℂ) * period = (k : ℂ) * period ↔ _
  rw [mul_left_inj' period_ne]
  norm_cast

private lemma phase_sub (f : Module.Dual ℚ ℂ) (x y : ℂ) :
    phase f x = phase f y ↔ phase f (x - y) = 1 := by
  simp only [phase, Complex.exp_eq_exp_iff_exp_sub_eq_one, map_sub, Rat.cast_sub, sub_mul]

private lemma phase_add (f : Module.Dual ℚ ℂ) (x y : ℂ) :
    phase f (x + y) = phase f x * phase f y := by
  simp only [phase, map_add, Rat.cast_add, add_mul, Complex.exp_add]

private lemma phase_eq_of_exp_eq {f : Module.Dual ℚ ℂ} (hf : f period = 1) {x y : ℂ}
    (h : Complex.exp x = Complex.exp y) : phase f x = phase f y := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp h)
  have e : x - y = k • period := by rw [zsmul_eq_mul]; exact hk
  rw [phase_sub, phase_one_iff, e, map_zsmul, hf]
  exact ⟨k, by simp⟩

private lemma perturb (f : Module.Dual ℚ ℂ) (hf : f period = 1) (z : ℂ)
    (hz : Complex.exp z ≠ 1) (he : phase f z = 1) :
    ∃ g : Module.Dual ℚ ℂ, g period = 0 ∧ g z = 1 := by
  have hne : z - f z • period ≠ 0 := by
    intro heq
    obtain ⟨k, hk⟩ := (phase_one_iff f z).mp he
    apply hz
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨k, ?_⟩
    rw [sub_eq_zero.mp heq, hk, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ hne
  refine ⟨l - l period • f, ?_, ?_⟩
  · simp [hf]
  · simpa [mul_comm] using (show l z - f z * l period = 1 by
      simpa using hl)

private def step (j : ℕ) : ℚ := 1 / ((j : ℚ) + 1)

private lemma step_nonintegral {j : ℕ} (hj : 0 < j) (k : ℤ) : step j ≠ k := by
  have hpos : 0 < step j := by unfold step; positivity
  have hlt : step j < 1 := by
    unfold step
    exact (div_lt_one (by positivity : (0 : ℚ) < j + 1)).mpr (by
      simpa using (show (0 : ℚ) < j by exact_mod_cast hj))
  intro he
  rw [he] at hpos hlt
  have hk : 0 < k := by exact_mod_cast hpos
  have hk' : k < 1 := by exact_mod_cast hlt
  omega

private lemma perturb_limit (f g : Module.Dual ℚ ℂ) (z : ℂ) :
    Tendsto (fun j => phase (f + step j • g) z) atTop (𝓝 (phase f z)) := by
  have h : Tendsto (fun j => (step j : ℂ)) atTop (𝓝 0) := by
    simpa only [step, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  have ht := (tendsto_const_nhds (x := (f z : ℂ)) |>.add
    (h.mul_const (g z : ℂ))).mul_const period
  simpa [phase, Function.comp_def] using (Complex.continuous_exp.tendsto _).comp ht

/-- Choose a rational projection taking the exponential period to one and avoiding
integral values at each listed nonperiod. -/
private theorem separate (s : Finset ℂ) :
    ∃ f : Module.Dual ℚ ℂ, f period = 1 ∧ ∀ z ∈ s, Complex.exp z ≠ 1 → phase f z ≠ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ period_ne
    exact ⟨f, hf, by simp⟩
  | @insert z s _ ih =>
    obtain ⟨f, hf, hs⟩ := ih
    by_cases hz : Complex.exp z ≠ 1 → phase f z ≠ 1
    · exact ⟨f, hf, (Finset.forall_mem_insert _ _ _).mpr ⟨hz, hs⟩⟩
    push Not at hz
    obtain ⟨g, hg, hg'⟩ := perturb f hf z hz.1 hz.2
    have hkeep : ∀ᶠ j in atTop, ∀ w ∈ s, Complex.exp w ≠ 1 → phase (f + step j • g) w ≠ 1 := by
      refine (eventually_all_finset s).mpr fun w hw => ?_
      by_cases h : Complex.exp w = 1
      · exact Eventually.of_forall fun _ h' => (h' h).elim
      · exact ((perturb_limit f g w).eventually_ne (hs w hw h)).mono fun _ he _ => he
    obtain ⟨j, hj, hj'⟩ := (hkeep.and (eventually_gt_atTop 0)).exists
    refine ⟨f + step j • g, by simp [hf, hg], (Finset.forall_mem_insert _ _ _).mpr ⟨?_, hj⟩⟩
    intro _ he
    obtain ⟨k, hk⟩ := (phase_one_iff f z).mp hz.2
    obtain ⟨l, hl⟩ := (phase_one_iff _ _).mp he
    apply step_nonintegral hj' (l - k)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hk, hg', smul_eq_mul, mul_one] at hl
    rw [Int.cast_sub, ← hl]
    ring

private lemma phase_pow_den (f : Module.Dual ℚ ℂ) (z : ℂ) : phase f z ^ (f z).den = 1 := by
  rw [phase, ← Complex.exp_nat_mul, ← mul_assoc]
  have hden : ((f z).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (f z).den_nz
  rw [Rat.cast_def, mul_div_cancel₀ _ hden]
  exact Complex.exp_int_mul_two_pi_mul_I _

end FinitePattern

open FinitePattern

/-- Replace finitely many nonzero complex numbers by roots of unity with a common
exponent `m`, preserving the equality pattern and all equalities of two products of pairs. -/
theorem exists_rootOfUnity_pattern {n : ℕ} (lam : Fin n → ℂˣ) :
    ∃ m : ℕ, 0 < m ∧ ∃ ν : Fin n → ℂ, (∀ i, ν i ^ m = 1) ∧
      (∀ i j, (lam i : ℂ) = lam j ↔ ν i = ν j) ∧
      (∀ i j k l, (lam i : ℂ) * lam l = lam j * lam k → ν i * ν l = ν j * ν k) := by
  classical
  let x : Fin n → ℂ := fun i => Complex.log (lam i : ℂ)
  have hex (i) : Complex.exp (x i) = lam i := Complex.exp_log (lam i).ne_zero
  let s := Finset.univ.image (fun ij : Fin n × Fin n => x ij.1 - x ij.2)
  obtain ⟨f, hf, hs⟩ := separate s
  let b : Fin n → ℕ := fun i => (f (x i)).den
  refine ⟨∏ i, b i, Finset.prod_pos (fun i _ => (f (x i)).pos), fun i => phase f (x i),
    ?_, ?_, ?_⟩
  · intro i
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    rw [hk, pow_mul, show phase f (x i) ^ b i = 1 from phase_pow_den f _, one_pow]
  · intro i j
    rw [← hex i, ← hex j]
    refine ⟨phase_eq_of_exp_eq hf, fun e => ?_⟩
    rw [phase_sub] at e
    rw [Complex.exp_eq_exp_iff_exp_sub_eq_one]
    by_contra hne
    exact hs _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩) hne e
  · intro i j k l he
    rw [← phase_add, ← phase_add]
    apply phase_eq_of_exp_eq hf
    simpa only [Complex.exp_add, hex] using he

end Langlands.Endoscopy.Data
