import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
# Evaluation coordinates on finite-dimensional spaces of functions

A finite-dimensional space `U` of complex functions on a set `X` has points `p_1, …, p_n` and
functions `e_1, …, e_n ∈ U` with `e_i(p_j) = δ_ij` and `u = ∑_i u(p_i) e_i` for every `u ∈ U`.
Consequences: a common weighted bound for all functions of `U` in terms of their values at the
points, and a bound for functions of several variables whose partial evaluations satisfy such
bounds. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Finset

/-- Evaluation coordinates: a finite-dimensional space `U` of complex functions on `X` has
points `p_i` and functions `e_i ∈ U` with `e_i(p_j) = δ_ij` and `u = ∑_i u(p_i) e_i` on `U`. -/
theorem exists_evaluationCoordinates {X : Type*} (U : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ U] :
    ∃ (n : ℕ) (p : Fin n → X) (e : Fin n → X → ℂ), (∀ i, e i ∈ U) ∧
      (∀ i j, e i (p j) = if i = j then 1 else 0) ∧ ∀ u ∈ U, u = ∑ i, u (p i) • e i := by
  suffices h : ∀ (d : ℕ) (U : Submodule ℂ (X → ℂ)), FiniteDimensional ℂ U →
      Module.finrank ℂ U = d → ∃ (n : ℕ) (p : Fin n → X) (e : Fin n → X → ℂ), (∀ i, e i ∈ U) ∧
        (∀ i j, e i (p j) = if i = j then 1 else 0) ∧ ∀ u ∈ U, u = ∑ i, u (p i) • e i from
    h _ U inferInstance rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U hfin hd
    by_cases hU : U = ⊥
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun u hu => ?_⟩
      rw [hU, Submodule.mem_bot] at hu
      simp [hu]
    · obtain ⟨u₀, hu₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      obtain ⟨x₀, hx₀⟩ : ∃ x, u₀ x ≠ 0 := by
        by_contra h
        exact hne (funext fun x => not_not.mp fun hx => h ⟨x, hx⟩)
      let U' : Submodule ℂ (X → ℂ) := U ⊓ LinearMap.ker (LinearMap.proj x₀)
      have hU'U : U' ≤ U := inf_le_left
      have : FiniteDimensional ℂ U' := Submodule.finiteDimensional_of_le hU'U
      have hlt : U' < U := by
        refine lt_of_le_of_ne hU'U fun h => hx₀ ?_
        have hmem : u₀ ∈ U' := h ▸ hu₀
        exact hmem.2
      have hd' : Module.finrank ℂ U' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨n, p, e, heU, hep, hspan⟩ := ih _ hd' U' inferInstance rfl
      have hex₀ : ∀ i, e i x₀ = 0 := fun i => (heU i).2
      let c : ℂ := (u₀ x₀)⁻¹
      let e₀ : X → ℂ := c • (u₀ - ∑ i, u₀ (p i) • e i)
      have he₀ : ∀ x, e₀ x = c * (u₀ x - ∑ i, u₀ (p i) * e i x) := by
        intro x
        simp [e₀, Finset.sum_apply]
      refine ⟨n + 1, Fin.cons x₀ p, Fin.cons e₀ e, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact U.smul_mem c (U.sub_mem hu₀ (U.sum_mem fun i _ => U.smul_mem _ (hU'U (heU i))))
        · exact hU'U (heU i)
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero, he₀, hex₀, mul_zero, Finset.sum_const_zero, sub_zero,
            ite_true]
          exact inv_mul_cancel₀ hx₀
        · simp only [Fin.cons_zero, Fin.cons_succ, he₀, hep, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, (Fin.succ_ne_zero j).symm,
            ite_false]
        · simp only [Fin.cons_zero, Fin.cons_succ, hex₀, Fin.succ_ne_zero, ite_false]
        · simp only [Fin.cons_succ, hep, Fin.succ_inj]
      · intro u hu
        let a : ℂ := u x₀ * c
        have hv : u - a • u₀ ∈ U' := by
          refine ⟨U.sub_mem hu (U.smul_mem a hu₀), ?_⟩
          change u x₀ - u x₀ * c * u₀ x₀ = 0
          rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one, sub_self]
        have hvx := hspan _ hv
        funext x
        have h := congrFun hvx x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, he₀]
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
        linear_combination h

/-- A finite-dimensional space of functions all bounded by multiples of a nonnegative weight
`h` has one constant `C` and points `p_0, …, p_n` with `|u(x)| ≤ C h(x) ∑_i |u(p_i)|` for every
`u ∈ U`. -/
theorem exists_weighted_bound {X : Type*} [Nonempty X] (U : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ U] (h : X → ℝ) (hh : ∀ x, 0 ≤ h x)
    (hU : ∀ u ∈ U, ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C * h x) :
    ∃ (n : ℕ) (p : Fin (n + 1) → X) (C : ℝ), 0 ≤ C ∧
      ∀ u ∈ U, ∀ x, ‖u x‖ ≤ C * h x * ∑ i, ‖u (p i)‖ := by
  obtain ⟨n, p, e, heU, -, hspan⟩ := exists_evaluationCoordinates U
  choose C hC using fun i => hU (e i) (heU i)
  let x₀ : X := Classical.arbitrary X
  refine ⟨n, Fin.cons x₀ p, ∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  intro u hu x
  have hux : u x = ∑ i, u (p i) * e i x := by
    have := congrFun (hspan u hu) x
    simpa [Finset.sum_apply] using this
  have hpts : ∑ i : Fin n, ‖u (p i)‖ ≤
      ∑ i : Fin (n + 1), ‖u ((Fin.cons x₀ p : Fin (n + 1) → X) i)‖ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_succ, Fin.cons_zero]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hsum : 0 ≤ ∑ i : Fin n, ‖u (p i)‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  calc ‖u x‖ = ‖∑ i, u (p i) * e i x‖ := by rw [hux]
    _ ≤ ∑ i, ‖u (p i)‖ * ‖e i x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ ∑ i, ‖u (p i)‖ * ((∑ j, |C j|) * h x) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (hC i x).trans (mul_le_mul_of_nonneg_right ?_ (hh x))
        exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    _ = (∑ j, |C j|) * h x * ∑ i : Fin n, ‖u (p i)‖ := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (∑ j, |C j|) * h x * ∑ i, ‖u ((Fin.cons x₀ p : Fin (n + 1) → X) i)‖ :=
        mul_le_mul_of_nonneg_left hpts
          (mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (hh x))

/-- Bounds for functions of several variables through partial evaluations. Let `S` be a set of
complex functions on `∏_i X_i` such that, for each coordinate `i`, every partial evaluation of
every `φ ∈ S` in the `i`-th variable is bounded by `C_i h_i(x)` times the sum of its values at
fixed points `p_i(a)`. Then one constant `K` gives
`|φ(m)| ≤ K ∏_i h_i(m_i) ∑_b |φ(p(b))|` for all `φ ∈ S`, the sum running over the finitely
many choices `p(b) = (p_i(b_i))_i` of the fixed points in every coordinate. -/
theorem exists_product_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (S : Set ((∀ i, X i) → ℂ)) (h : ∀ i, X i → ℝ) (hh : ∀ i x, 0 ≤ h i x)
    (n : ι → ℕ) (p : ∀ i, Fin (n i + 1) → X i) (C : ι → ℝ)
    (hS : ∀ i, ∀ φ ∈ S, ∀ (m : ∀ i, X i) (x : X i),
      ‖φ (Function.update m i x)‖ ≤ C i * h i x * ∑ a, ‖φ (Function.update m i (p i a))‖) :
    ∃ K : ℝ, ∀ φ ∈ S, ∀ m : ∀ i, X i,
      ‖φ m‖ ≤ K * (∏ i, h i (m i)) * ∑ b : (∀ i, Fin (n i + 1)), ‖φ fun i => p i (b i)‖ := by
  let R (T : Finset ι) (m : ∀ i, X i) (b : ∀ i, Fin (n i + 1)) : ∀ i, X i :=
    fun i => if i ∈ T then p i (b i) else m i
  suffices hT : ∀ T : Finset ι, ∃ K : ℝ, 0 ≤ K ∧ ∀ φ ∈ S, ∀ m : ∀ i, X i,
      ‖φ m‖ ≤ K * (∏ i ∈ T, h i (m i)) * ∑ b : (∀ i, Fin (n i + 1)), ‖φ (R T m b)‖ by
    obtain ⟨K, -, hK⟩ := hT Finset.univ
    refine ⟨K, fun φ hφ m => ?_⟩
    have hR : ∀ b, R Finset.univ m b = fun i => p i (b i) := by
      intro b
      funext i
      simp [R]
    simpa only [hR] using hK φ hφ m
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_le_one, fun φ _ m => ?_⟩
    have hR : ∀ b, R ∅ m b = m := by
      intro b
      funext i
      simp [R]
    simp only [hR, Finset.prod_empty, mul_one, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ (Fintype.card (∀ i, Fin (n i + 1)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    nlinarith [norm_nonneg (φ m)]
  | insert j T hj ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    let c : ℝ := (Fintype.card (∀ i, Fin (n i + 1)) : ℝ) * ((n j + 1 : ℕ) : ℝ) * |C j|
    have hc0 : 0 ≤ c := by positivity
    refine ⟨K * c, mul_nonneg hK0 hc0, fun φ hφ m => ?_⟩
    let tot : ℝ := ∑ b : (∀ i, Fin (n i + 1)), ‖φ (R (insert j T) m b)‖
    have htot0 : 0 ≤ tot := Finset.sum_nonneg fun b _ => norm_nonneg _
    have hupd : ∀ b a, Function.update (R T m b) j (p j a) =
        R (insert j T) m (Function.update b j a) := by
      intro b a
      funext i
      by_cases hij : i = j
      · subst hij
        simp [R]
      · simp [R, Finset.mem_insert, hij]
    have hfix : ∀ b, Function.update (R T m b) j (m j) = R T m b := by
      intro b
      funext i
      by_cases hij : i = j
      · subst hij
        simp [R, hj]
      · simp [Function.update_of_ne hij]
    have hstep : ∀ b, ‖φ (R T m b)‖ ≤ ((n j + 1 : ℕ) : ℝ) * |C j| * h j (m j) * tot := by
      intro b
      have h1 := hS j φ hφ (R T m b) (m j)
      rw [hfix] at h1
      have h2 : ∑ a, ‖φ (Function.update (R T m b) j (p j a))‖ ≤
          ((n j + 1 : ℕ) : ℝ) * tot := by
        calc ∑ a, ‖φ (Function.update (R T m b) j (p j a))‖ ≤ ∑ _a : Fin (n j + 1), tot := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [hupd]
              exact Finset.single_le_sum (f := fun b' => ‖φ (R (insert j T) m b')‖)
                (fun b' _ => norm_nonneg _) (Finset.mem_univ _)
          _ = ((n j + 1 : ℕ) : ℝ) * tot := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : C j * h j (m j) ≤ |C j| * h j (m j) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hh j (m j))
      have h4 : 0 ≤ ∑ a, ‖φ (Function.update (R T m b) j (p j a))‖ :=
        Finset.sum_nonneg fun a _ => norm_nonneg _
      calc ‖φ (R T m b)‖ ≤ C j * h j (m j) * ∑ a, ‖φ (Function.update (R T m b) j (p j a))‖ :=
            h1
        _ ≤ |C j| * h j (m j) * (((n j + 1 : ℕ) : ℝ) * tot) := by
            refine (mul_le_mul_of_nonneg_right h3 h4).trans ?_
            exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (hh j (m j)))
        _ = ((n j + 1 : ℕ) : ℝ) * |C j| * h j (m j) * tot := by ring
    have hsum : ∑ b : (∀ i, Fin (n i + 1)), ‖φ (R T m b)‖ ≤
        (Fintype.card (∀ i, Fin (n i + 1)) : ℝ) *
          (((n j + 1 : ℕ) : ℝ) * |C j| * h j (m j) * tot) := by
      calc ∑ b : (∀ i, Fin (n i + 1)), ‖φ (R T m b)‖ ≤
            ∑ _b : (∀ i, Fin (n i + 1)), ((n j + 1 : ℕ) : ℝ) * |C j| * h j (m j) * tot :=
            Finset.sum_le_sum fun b _ => hstep b
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hP0 : 0 ≤ ∏ i ∈ T, h i (m i) := Finset.prod_nonneg fun i _ => hh i (m i)
    calc ‖φ m‖ ≤ K * (∏ i ∈ T, h i (m i)) * ∑ b : (∀ i, Fin (n i + 1)), ‖φ (R T m b)‖ :=
          hK φ hφ m
      _ ≤ K * (∏ i ∈ T, h i (m i)) * ((Fintype.card (∀ i, Fin (n i + 1)) : ℝ) *
            (((n j + 1 : ℕ) : ℝ) * |C j| * h j (m j) * tot)) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hK0 hP0)
      _ = K * c * (∏ i ∈ insert j T, h i (m i)) * tot := by
          rw [Finset.prod_insert hj]
          ring

end Langlands.NormalizedIntertwining.Archimedean
