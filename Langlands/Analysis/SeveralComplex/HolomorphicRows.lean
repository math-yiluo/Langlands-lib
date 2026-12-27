import Langlands.Analysis.SeveralComplex.EventualRelations
import Langlands.Analysis.PolynomialExponentialConeDecay

/-! Linear evaluations of holomorphic tuples and limits of sampled pairings. -/

noncomputable section
open Filter Topology Polynomial

namespace Langlands.Analysis.SeveralComplex

variable {d : ℕ} {U : Set (Fin d → ℂ)} {z : ℕ → U}

/-- Each row is given by a single linear form at its parameter, applied to all the
column tuples. The number of holomorphic coordinates is finite and common to the matrix. -/
def HasHolomorphicRows (z : ℕ → U) (A : ℕ → ℕ → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : ℕ → (I → ℂ) →ₗ[ℂ] ℂ)
    (f : ℕ → I → holomorphicFunctions U), ∀ n j, A n j = c n (fun i => (f j i).val (z n))

namespace HasHolomorphicRows

variable {A B : ℕ → ℕ → ℂ}

theorem sub (hA : HasHolomorphicRows z A) (hB : HasHolomorphicRows z B) :
    HasHolomorphicRows z (fun n j => A n j - B n j) := by
  obtain ⟨I, _, c, f, hf⟩ := hA
  obtain ⟨J, _, e, g, hg⟩ := hB
  refine ⟨I ⊕ J, inferInstance, fun n => (c n).comp (LinearMap.funLeft ℂ ℂ Sum.inl) -
    (e n).comp (LinearMap.funLeft ℂ ℂ Sum.inr), fun j => Sum.elim (f j) (g j), ?_⟩
  intro n j
  exact congrArg₂ (· - ·) (hf n j) (hg n j)

theorem mul_separated (hA : HasHolomorphicRows z A) (a b : ℕ → ℂ) :
    HasHolomorphicRows z (fun n j => a n * b j * A n j) := by
  obtain ⟨I, hI, c, f, hf⟩ := hA
  refine ⟨I, hI, fun n => a n • c n, fun j i => b j • f j i, ?_⟩
  intro n j
  change a n * b j * A n j = a n * c n (b j • fun i => (f j i).val (z n))
  rw [hf, map_smul, smul_eq_mul, mul_assoc]

/-- Eventually vanishing columns have a common vanishing tail. -/
theorem uniform (hA : HasHolomorphicRows z A) (hU : IsOpen U) {p : U}
    (hz : Tendsto z atTop (𝓝 p)) :
    ∃ N : ℕ, ∀ j, (∀ᶠ n in atTop, A n j = 0) → ∀ n ≥ N, A n j = 0 := by
  obtain ⟨I, hI, c, f, hf⟩ := hA
  obtain ⟨N, hN⟩ := uniform_eventual_relations hU hz c
  refine ⟨N, fun j => ?_⟩
  simp only [hf]
  exact hN (f j)

end HasHolomorphicRows

private theorem shift_limit (D : ℂ[X]) {v : ℕ → ℂ} {a : ℂ} (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto (aeval seqShift D v) atTop (𝓝 (D.eval 1 * a)) := by
  have he : aeval seqShift D v = fun p =>
      ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * v (p + k) :=
    funext (aeval_seqShift_apply D v)
  rw [he, eval_eq_sum_range, Finset.sum_mul]
  simp only [one_pow, mul_one]
  exact tendsto_finsetSum _ fun k _ => (hv.comp (tendsto_add_atTop_nat k)).const_mul _

private theorem constant_of_shift_pow (l : ℕ) {v : ℕ → ℂ} {a : ℂ}
    (hv : Tendsto v atTop (𝓝 a)) (h : aeval seqShift (((X : ℂ[X]) - 1) ^ l) v = 0) :
    ∀ k, v k = a := by
  induction l generalizing v a with
  | zero =>
    simp only [pow_zero, map_one, Module.End.one_apply] at h
    subst v
    have ha : (0 : ℂ) = a := tendsto_nhds_unique tendsto_const_nhds hv
    exact fun _ => ha
  | succ l ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply] at h
    have he := ih (shift_limit (X - 1) hv) h
    have hs : ∀ k, v (k + 1) = v k := by
      intro k
      simpa [sub_eq_zero] using he k
    have hc : ∀ k, v k = v 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k hk => exact (hs k).trans hk
    have ha : v 0 = a := tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (hc k).symm) hv
    exact fun k => (hc k).trans ha

variable {J : Type*} (a b : J → ℕ → ℂ)

private def factors (s : Finset J) (n j : ℕ) : ℂ[X] :=
  ∏ i ∈ s, (X - C (a i n * b i j))

private theorem rows_shift_prod (s : Finset J) {M : ℕ → ℕ → ℕ → ℂ}
    (hM : ∀ k, HasHolomorphicRows z (fun n j => M n j k)) :
    ∀ k, HasHolomorphicRows z (fun n j => aeval seqShift (factors a b s n j) (M n j) k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [factors] using hM
  | @insert i s hi ih =>
    intro k
    simpa only [factors, Finset.prod_insert hi, map_mul, Module.End.mul_apply, map_sub, aeval_X,
      aeval_C, LinearMap.sub_apply, Pi.sub_apply, seqShift_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using
      (ih (k + 1)).sub ((ih k).mul_separated (a i) (b i))

private theorem rows_shift_pow (s : Finset J) (l : ℕ) {M : ℕ → ℕ → ℕ → ℂ}
    (hM : ∀ k, HasHolomorphicRows z (fun n j => M n j k)) :
    ∀ k, HasHolomorphicRows z (fun n j => aeval seqShift (factors a b s n j ^ l) (M n j) k) := by
  induction l with
  | zero => simpa using hM
  | succ l ih =>
    simpa only [pow_succ', map_mul, Module.End.mul_apply] using
      rows_shift_prod a b s (M := fun n j => aeval seqShift (factors a b s n j ^ l) (M n j)) ih

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Fintype J]

private theorem annihilate_sample {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {P : V → ℂ} (n j : ℕ)
    (v w : V) (hP : IsPolyExpWithin A l P)
    (hA : ∀ u ∈ A, Complex.exp (u w) = 1 ∨ ∃ i, Complex.exp (u w) = a i n * b i j) :
    aeval seqShift ((X - 1) ^ l * factors a b Finset.univ n j ^ l)
      (fun k : ℕ => P (v + (k : ℝ) • w)) = 0 := by
  classical
  obtain ⟨m, r, hm, hr, h⟩ := hP.exists_seqShift_annihilator v w
  rw [List.map_ofFn, List.prod_ofFn] at h
  let D := (X - 1) * factors a b Finset.univ n j
  have hd : (∏ i : Fin m, (X - C (r i))) ∣ D ^ l := by
    refine dvd_trans ?_ (pow_dvd_pow D hm)
    rw [show D ^ m = ∏ _ : Fin m, D by simp]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    obtain ⟨u, hu, he⟩ := hr i
    rw [he]
    rcases hA u hu with h1 | ⟨k, hk⟩
    · rw [h1, map_one]
      exact dvd_mul_right _ _
    · rw [hk]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _
  rw [← mul_pow]
  obtain ⟨Q, hQ⟩ := hd
  rw [show (X - 1) * factors a b Finset.univ n j = D from rfl, hQ, mul_comm, map_mul,
    Module.End.mul_apply]
  change aeval seqShift Q (aeval seqShift (∏ i, ((fun c => X - C c) ∘ r) i) _) = _
  rw [h, map_zero]

/-- An infinite matrix of sampled polynomial exponentials cannot tend entrywise to a
nonzero diagonal matrix if its rows are holomorphic evaluations at each sampling time.
The sampled exponential bases must come from a fixed finite list of separated products
and the constant base. Only the products on the diagonal have to avoid one. -/
theorem no_diagonal_polyExp_limit (hU : IsOpen U) {p : U} (hz : Tendsto z atTop (𝓝 p))
    (v w : V) (l : ℕ) (hdiag : ∀ i n, a i n * b i n ≠ 1)
    (M : ℕ → ℕ → ℕ → ℂ) (hM : ∀ k, HasHolomorphicRows z (fun n j => M n j k))
    (hpoly : ∀ n j, ∃ (A : Set (V →ₗ[ℝ] ℂ)) (P : V → ℂ), IsPolyExpWithin A l P ∧
      (∀ u ∈ A, Complex.exp (u w) = 1 ∨ ∃ i, Complex.exp (u w) = a i n * b i j) ∧
      ∀ k : ℕ, M n j k = P (v + (k : ℝ) • w))
    (L : ℕ → ℕ → ℂ) (hlim : ∀ n j, Tendsto (M n j) atTop (𝓝 (L n j)))
    (hoff : ∀ n j, j < n → L n j = 0) (hon : ∀ n, L n n ≠ 0) : False := by
  let D := fun n j => factors a b Finset.univ n j ^ l
  have he : ∀ n j, aeval seqShift (D n j) (M n j) 0 = (D n j).eval 1 * L n j := by
    intro n j
    apply constant_of_shift_pow l (shift_limit (D n j) (hlim n j)) _ 0
    rw [← Module.End.mul_apply, ← map_mul]
    obtain ⟨A, P, hP, hA, h⟩ := hpoly n j
    rw [funext h]
    exact annihilate_sample a b n j v w hP hA
  have hr := rows_shift_pow a b Finset.univ l (M := M) hM 0
  obtain ⟨N, hN⟩ := hr.uniform hU hz
  have hzero : ∀ᶠ n in atTop, aeval seqShift (D n N) (M n N) 0 = 0 := by
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [he, hoff n N hn, mul_zero]
  have h := hN N hzero N le_rfl
  change aeval seqShift (D N N) (M N N) 0 = 0 at h
  rw [he] at h
  refine mul_ne_zero ?_ (hon N) h
  simp only [D, factors, eval_pow, eval_prod, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hdiag i N).symm)

end Langlands.Analysis.SeveralComplex
