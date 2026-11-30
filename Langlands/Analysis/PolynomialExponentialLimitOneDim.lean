import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination

/-! # One-variable polynomial exponential sums and their limits

Functions `t ↦ ∑ᵢ pᵢ(t) e^{cᵢ t}` of a real variable `t`, with complex polynomials `pᵢ` and
complex exponents `cᵢ`, written `ev s c p`. With roots `r₀, …, r_{N-1}` such that every
exponent `cᵢ` occurs among them more than `deg pᵢ` times, such a function is the first coordinate
of the solution `exp(t B(r)) Y` of the bidiagonal system `F' = B(r) F`, where `B(r)` has the
diagonal `r` and ones above the diagonal (`ev_eq_sol`). This presentation depends continuously
on the roots, which gives the limit lemma `tendsto_of_sample` for sequences with converging
roots. The remaining results are the linear independence of the functions `tᵏ e^{ct}`
(`ev_eq_zero_of_forall`), the annihilation of solutions by `∏ᵢ (d/dt - rᵢ)`
(`ev_T_eq_zero_of_eq_sol`), finite sampling sets (`exists_sample`), and the description of the
solution space by monomial exponentials (`range_solLin`, `sol_eq_sum_mono`). -/

noncomputable section

open Filter Topology Polynomial

set_option autoImplicit false

namespace Langlands.Analysis.PolyExpLimit

/-! ### Polynomial operators -/

/-- `p ↦ p' + c p`: the derivative of `p(t) e^{ct}` is `(shiftDer c p)(t) e^{ct}`. -/
def shiftDer (c : ℂ) (p : ℂ[X]) : ℂ[X] := derivative p + C c * p

/-- `shiftComp a j = shiftDer (a (j - 1)) ∘ ⋯ ∘ shiftDer (a 0)`. -/
def shiftComp (a : ℕ → ℂ) : ℕ → ℂ[X] → ℂ[X]
  | 0, p => p
  | j + 1, p => shiftDer (a j) (shiftComp a j p)

/-- The number of `i < j` with `a i = 0`. -/
def zeroCount (a : ℕ → ℂ) (j : ℕ) : ℕ := ((Finset.range j).filter fun i => a i = 0).card

theorem shiftDer_derivative (c : ℂ) (p : ℂ[X]) :
    shiftDer c (derivative p) = derivative (shiftDer c p) := by
  simp [shiftDer]

theorem shiftComp_derivative (a : ℕ → ℂ) (j : ℕ) (p : ℂ[X]) :
    shiftComp a j (derivative p) = derivative (shiftComp a j p) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [shiftComp, ih, shiftDer_derivative]

theorem zeroCount_succ (a : ℕ → ℂ) (j : ℕ) :
    zeroCount a (j + 1) = zeroCount a j + if a j = 0 then 1 else 0 := by
  unfold zeroCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem shiftDer_eq_zero {c : ℂ} (hc : c ≠ 0) {q : ℂ[X]} (h : shiftDer c q = 0) : q = 0 := by
  by_contra hq
  have h1 := congrArg (fun p => p.coeff q.natDegree) h
  simp only [shiftDer, coeff_add, coeff_derivative, coeff_C_mul, coeff_zero] at h1
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, zero_add] at h1
  exact mul_ne_zero hc (leadingCoeff_ne_zero.mpr hq) h1

/-- If enough of the shifts vanish, `shiftComp` kills `p`. -/
theorem shiftComp_eq_zero_of_iterate (a : ℕ → ℂ) (j : ℕ) (p : ℂ[X])
    (h : derivative^[zeroCount a j] p = 0) : shiftComp a j p = 0 := by
  induction j generalizing p with
  | zero => simpa [zeroCount, shiftComp] using h
  | succ j ih =>
    rw [zeroCount_succ] at h
    simp only [shiftComp]
    split_ifs at h with haj
    · rw [Function.iterate_succ_apply] at h
      have := ih _ h
      rw [shiftComp_derivative] at this
      simp [shiftDer, haj, this]
    · rw [add_zero] at h
      simp [shiftDer, ih p h]

/-- Conversely, if `shiftComp` kills `p`, then so does the corresponding power of the
derivative. -/
theorem iterate_eq_zero_of_shiftComp (a : ℕ → ℂ) (j : ℕ) (p : ℂ[X])
    (h : shiftComp a j p = 0) : derivative^[zeroCount a j] p = 0 := by
  induction j generalizing p with
  | zero => simpa [zeroCount, shiftComp] using h
  | succ j ih =>
    rw [zeroCount_succ]
    simp only [shiftComp] at h
    split_ifs with haj
    · rw [Function.iterate_succ_apply]
      apply ih
      rw [shiftComp_derivative]
      simpa [shiftDer, haj] using h
    · rw [add_zero]
      exact ih p (shiftDer_eq_zero haj h)

/-! ### Polynomial exponential sums of one real variable -/

/-- `ev s c p t = ∑_{i ∈ s} pᵢ(t) e^{cᵢ t}`. -/
def ev {ι : Type*} (s : Finset ι) (c : ι → ℂ) (p : ι → ℂ[X]) (t : ℝ) : ℂ :=
  ∑ i ∈ s, (p i).eval (t : ℂ) * Complex.exp (c i * t)

/-- The polynomials after applying `(d/dt - r_{j-1}) ⋯ (d/dt - r₀)` to `ev s c p`. -/
def T {ι : Type*} (c : ι → ℂ) (r : ℕ → ℂ) (j : ℕ) (p : ι → ℂ[X]) : ι → ℂ[X] :=
  fun i => shiftComp (fun n => c i - r n) j (p i)

theorem hasDerivAt_ofReal_comp {f : ℂ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' (t : ℂ)) :
    HasDerivAt (fun s : ℝ => f (s : ℂ)) f' t :=
  hf.comp_ofReal

/-- `evC s c p z = ∑_{i ∈ s} pᵢ(z) e^{cᵢ z}` for complex `z`; `ev s c p t = evC s c p t`. -/
def evC {ι : Type*} (s : Finset ι) (c : ι → ℂ) (p : ι → ℂ[X]) (z : ℂ) : ℂ :=
  ∑ i ∈ s, (p i).eval z * Complex.exp (c i * z)

theorem ev_eq_evC {ι : Type*} (s : Finset ι) (c : ι → ℂ) (p : ι → ℂ[X]) (t : ℝ) :
    ev s c p t = evC s c p (t : ℂ) := rfl

theorem hasDerivAt_termC (c : ℂ) (p : ℂ[X]) (z : ℂ) :
    HasDerivAt (fun z : ℂ => p.eval z * Complex.exp (c * z))
      ((shiftDer c p).eval z * Complex.exp (c * z)) z := by
  have h1 : HasDerivAt (fun z : ℂ => p.eval z * Complex.exp (c * z))
      ((derivative p).eval z * Complex.exp (c * z) +
        p.eval z * (Complex.exp (c * z) * (c * 1))) z :=
    (p.hasDerivAt _).mul ((hasDerivAt_id z).const_mul c).cexp
  convert h1 using 1
  simp only [shiftDer, eval_add, eval_mul, eval_C]
  ring

theorem hasDerivAt_evC {ι : Type*} (s : Finset ι) (c : ι → ℂ) (p : ι → ℂ[X]) (z : ℂ) :
    HasDerivAt (evC s c p) (evC s c (fun i => shiftDer (c i) (p i)) z) z := by
  unfold evC
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_termC (c i) (p i) z

theorem hasDerivAt_evC_T {ι : Type*} (s : Finset ι) (c : ι → ℂ) (r : ℕ → ℂ) (j : ℕ)
    (p : ι → ℂ[X]) (z : ℂ) :
    HasDerivAt (evC s c (T c r j p))
      (evC s c (T c r (j + 1) p) z + r j * evC s c (T c r j p) z) z := by
  convert hasDerivAt_evC s c (T c r j p) z using 1
  simp only [evC, T, shiftComp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [shiftDer, eval_add, eval_mul, eval_C]
  ring

theorem hasDerivAt_ev_T {ι : Type*} (s : Finset ι) (c : ι → ℂ) (r : ℕ → ℂ) (j : ℕ)
    (p : ι → ℂ[X]) (t : ℝ) :
    HasDerivAt (ev s c (T c r j p)) (ev s c (T c r (j + 1) p) t + r j * ev s c (T c r j p) t) t :=
  hasDerivAt_ofReal_comp (hasDerivAt_evC_T s c r j p t)

/-- **Linear independence of `tᵏ e^{ct}`.** A sum `∑_{i ∈ s} pᵢ(t) e^{cᵢ t}` with pairwise distinct
exponents that vanishes for every real `t` has zero polynomial coefficients. -/
theorem ev_eq_zero_of_forall {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ)
    (hc : Set.InjOn c s) (p : ι → ℂ[X]) (h : ∀ t, ev s c p t = 0) : ∀ i ∈ s, p i = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | insert a s ha ih =>
    have hiter : ∀ j t, ev (insert a s) c (T c (fun _ => c a) j p) t = 0 := by
      intro j
      induction j with
      | zero => exact h
      | succ j ihj =>
        intro t
        have h1 := hasDerivAt_ev_T (insert a s) c (fun _ => c a) j p t
        have h2 : HasDerivAt (ev (insert a s) c (T c (fun _ => c a) j p)) 0 t := by
          rw [show ev (insert a s) c (T c (fun _ => c a) j p) = fun _ => 0 from funext ihj]
          exact hasDerivAt_const t 0
        have := h1.unique h2
        rwa [ihj t, mul_zero, add_zero] at this
    set M := (p a).natDegree + 1
    have hTa : T c (fun _ => c a) M p a = 0 := by
      apply shiftComp_eq_zero_of_iterate
      have : zeroCount (fun _ => c a - c a) M = M := by simp [zeroCount]
      rw [this]
      exact iterate_derivative_eq_zero (Nat.lt_succ_self _)
    have hs : ∀ t, ev s c (T c (fun _ => c a) M p) t = 0 := by
      intro t
      have := hiter M t
      unfold ev at this ⊢
      rw [Finset.sum_insert ha, hTa] at this
      simpa using this
    have hT := ih (hc.mono (by simp)) _ hs
    have hps : ∀ i ∈ s, p i = 0 := by
      intro i hi
      have hne : c i - c a ≠ 0 := by
        intro h0
        have := hc (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) (sub_eq_zero.mp h0)
        exact ha (this ▸ hi)
      have h0 : zeroCount (fun _ => c i - c a) M = 0 := by simp [zeroCount, hne]
      have := iterate_eq_zero_of_shiftComp _ _ _ (hT i hi)
      rwa [h0] at this
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have hpa : ∀ t : ℝ, (p i).eval (t : ℂ) = 0 := by
        intro t
        have := h t
        unfold ev at this
        rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun j hj => by rw [hps j hj, eval_zero,
          zero_mul]), add_zero] at this
        simpa [Complex.exp_ne_zero] using this
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
      rintro _ ⟨t, rfl⟩
      exact hpa t
    · exact hps i hi

/-! ### The bidiagonal system -/

/-- Operators on `ℂ^N`. -/
abbrev Op (N : ℕ) := (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)

/-- The linear map `Y ↦ (rⱼ Yⱼ + Y_{j+1})ⱼ` with `Y_N = 0`. -/
def bidiagLin (N : ℕ) (r : ℕ → ℂ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun Y j := r j * Y j + if h : j.val + 1 < N then Y ⟨j.val + 1, h⟩ else 0
  map_add' Y Z := by
    ext j
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' a Y := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The bidiagonal matrix `B(r)`: diagonal `r₀, …, r_{N-1}`, ones above the diagonal. -/
def bidiag (N : ℕ) (r : ℕ → ℂ) : Op N := LinearMap.toContinuousLinearMap (bidiagLin N r)

theorem bidiag_apply (N : ℕ) (r : ℕ → ℂ) (Y : Fin N → ℂ) (j : Fin N) :
    bidiag N r Y j = r j * Y j + if h : j.val + 1 < N then Y ⟨j.val + 1, h⟩ else 0 := rfl

/-- The first coordinate (zero when `N = 0`). -/
def head (N : ℕ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  if h : 0 < N then ContinuousLinearMap.proj (⟨0, h⟩ : Fin N) else 0

/-- `sol N r Y t`: the first coordinate of `exp(t B(r)) Y`. -/
def sol (N : ℕ) (r : ℕ → ℂ) (Y : Fin N → ℂ) (t : ℝ) : ℂ :=
  head N (NormedSpace.exp ((t : ℂ) • bidiag N r) Y)

theorem exp_smul_mul_exp_smul_neg {N : ℕ} (B : Op N) (t : ℂ) :
    NormedSpace.exp (t • B) * NormedSpace.exp (t • -B) = 1 := by
  have hc : Commute (t • B) (t • -B) := by
    show (t • B) * (t • -B) = (t • -B) * (t • B)
    ext Y j
    simp [map_smul, map_neg]
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hc, smul_neg, add_neg_cancel,
    NormedSpace.exp_zero]
  · exact (NormedSpace.expSeries_radius_eq_top ℂ (Op N)).symm ▸ edist_lt_top _ _
  · exact (NormedSpace.expSeries_radius_eq_top ℂ (Op N)).symm ▸ edist_lt_top _ _

theorem exp_smul_neg_mul_exp_smul {N : ℕ} (B : Op N) (t : ℂ) :
    NormedSpace.exp (t • -B) * NormedSpace.exp (t • B) = 1 := by
  have hc : Commute (t • -B) (t • B) := by
    show (t • -B) * (t • B) = (t • B) * (t • -B)
    ext Y j
    simp [map_smul, map_neg]
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hc, smul_neg, neg_add_cancel,
    NormedSpace.exp_zero]
  · exact (NormedSpace.expSeries_radius_eq_top ℂ (Op N)).symm ▸ edist_lt_top _ _
  · exact (NormedSpace.expSeries_radius_eq_top ℂ (Op N)).symm ▸ edist_lt_top _ _

theorem continuous_exp_op (N : ℕ) : Continuous (NormedSpace.exp : Op N → Op N) :=
  continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

theorem hasDerivAt_flowC {N : ℕ} (B : Op N) (Y : Fin N → ℂ) (z : ℂ) :
    HasDerivAt (fun u : ℂ => NormedSpace.exp (u • B) Y) (B (NormedSpace.exp (z • B) Y)) z := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) B z).clm_apply (hasDerivAt_const z Y)
  simpa using h

theorem hasDerivAt_flow_coord (N : ℕ) (r : ℕ → ℂ) (Y : Fin N → ℂ) (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • bidiag N r) Y j)
      (r j * NormedSpace.exp ((t : ℂ) • bidiag N r) Y j +
        if h : j.val + 1 < N then NormedSpace.exp ((t : ℂ) • bidiag N r) Y ⟨j.val + 1, h⟩
        else 0) t :=
  hasDerivAt_ofReal_comp (hasDerivAt_pi.mp (hasDerivAt_flowC (bidiag N r) Y t) j)

/-- **Injectivity.** If the first coordinate of `exp(t B(r)) Y` vanishes on a nonempty open set of
real `t`, then `Y = 0`. -/
theorem eq_zero_of_sol_eq_zero {N : ℕ} {r : ℕ → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hne : I.Nonempty) {Y : Fin N → ℂ} (h : ∀ t ∈ I, sol N r Y t = 0) : Y = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  set F : ℝ → Fin N → ℂ := fun s => NormedSpace.exp ((s : ℂ) • bidiag N r) Y with hFdef
  have key : ∀ j : ℕ, ∀ hj : j < N, ∀ t ∈ I, F t ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj t ht
      have := h t ht
      simpa [sol, head, hN, F] using this
    | succ j ih =>
      intro hj t ht
      have hj' : j < N := Nat.lt_of_succ_lt hj
      have h1 := hasDerivAt_flow_coord N r Y t ⟨j, hj'⟩
      have h2 : HasDerivAt (fun s => F s ⟨j, hj'⟩) 0 t := by
        apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
        filter_upwards [hI.mem_nhds ht] with s hs using ih hj' s hs
      have := h1.unique h2
      simp only [hj, ↓reduceDIte] at this
      have h3 := ih hj' t ht
      simp only [F] at h3
      rw [h3, mul_zero, zero_add] at this
      exact this
  obtain ⟨t₀, ht₀⟩ := hne
  have hF0 : F t₀ = 0 := funext fun j => key j.val j.isLt t₀ ht₀
  calc Y = (NormedSpace.exp ((t₀ : ℂ) • -bidiag N r) *
        NormedSpace.exp ((t₀ : ℂ) • bidiag N r)) Y := by
          rw [exp_smul_neg_mul_exp_smul]; rfl
    _ = 0 := by
      rw [mul_apply_eq_comp]
      change (NormedSpace.exp ((t₀ : ℂ) • -bidiag N r)) (F t₀) = 0
      rw [hF0, map_zero]

/-- **Presentation by the bidiagonal system.** If every exponent `c k` occurs among the roots
`r 0, …, r (N - 1)` more than `deg (p k)` times, then `ev s c p` is `t ↦ sol N r Y t` for some
`Y`. -/
theorem ev_eq_sol {ι : Type*} (s : Finset ι) (c : ι → ℂ) (p : ι → ℂ[X]) (N : ℕ) (r : ℕ → ℂ)
    (hp : ∀ k ∈ s, (p k).natDegree < zeroCount (fun i => c k - r i) N) :
    ∃ Y : Fin N → ℂ, ∀ t, ev s c p t = sol N r Y t := by
  have hTN : ∀ z, evC s c (T c r N p) z = 0 := by
    intro z
    unfold evC
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [show T c r N p k = 0 from
      shiftComp_eq_zero_of_iterate _ _ _ (iterate_derivative_eq_zero (hp k hk))]
    simp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, fun t => ?_⟩
    rw [show sol 0 r 0 t = 0 by simp [sol, head]]
    exact hTN t
  set Φ : ℂ → Fin N → ℂ := fun z j => evC s c (T c r j p) z with hΦdef
  have hΦ : ∀ z, HasDerivAt Φ (bidiag N r (Φ z)) z := by
    intro z
    rw [hasDerivAt_pi]
    intro j
    have h := hasDerivAt_evC_T s c r j p z
    rw [bidiag_apply]
    convert h using 1
    split_ifs with hj
    · simp only [Φ]
      ring
    · have : j.val + 1 = N := by omega
      simp only [Φ]
      rw [this, hTN]
      ring
  set Ψ : ℂ → Fin N → ℂ := fun z => NormedSpace.exp (z • -bidiag N r) (Φ z) with hΨdef
  have hΨ : ∀ z, HasDerivAt Ψ 0 z := by
    intro z
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-bidiag N r) z).clm_apply (hΦ z)
    convert h1 using 1
    simp
  have hconst : ∀ z, Ψ z = Ψ 0 := fun z =>
    is_const_of_deriv_eq_zero (fun z => (hΨ z).differentiableAt) (fun z => (hΨ z).deriv) z 0
  refine ⟨Φ 0, fun t => ?_⟩
  have hΨ0 : Ψ 0 = Φ 0 := by
    simp [Ψ, zero_smul, NormedSpace.exp_zero]
  have hΦt : Φ t = NormedSpace.exp ((t : ℂ) • bidiag N r) (Φ 0) := by
    rw [← hΨ0, ← hconst t]
    simp only [Ψ]
    rw [← mul_apply_eq_comp (NormedSpace.exp ((t : ℂ) • bidiag N r)), exp_smul_mul_exp_smul_neg]
    rfl
  simp only [sol, head, hN, ↓reduceDIte]
  rw [← hΦt]
  rfl

/-- **Annihilation.** If `ev s c q = sol N r Y`, then `(d/dt - r_{N-1}) ⋯ (d/dt - r₀)` kills
`ev s c q`, computed termwise on the polynomial coefficients. -/
theorem ev_T_eq_zero_of_eq_sol {ι : Type*} (s : Finset ι) (c : ι → ℂ) (q : ι → ℂ[X]) (N : ℕ)
    (r : ℕ → ℂ) (Y : Fin N → ℂ) (h : ∀ t, ev s c q t = sol N r Y t) :
    ∀ t, ev s c (T c r N q) t = 0 := by
  set F : ℝ → Fin N → ℂ := fun t => NormedSpace.exp ((t : ℂ) • bidiag N r) Y with hFdef
  have key : ∀ j ≤ N, ∀ t, ev s c (T c r j q) t = if hj : j < N then F t ⟨j, hj⟩ else 0 := by
    intro j
    induction j with
    | zero =>
      intro _ t
      rw [show T c r 0 q = q from rfl]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simpa [sol, head] using h t
      · simp only [hN, ↓reduceDIte]
        exact (h t).trans (by simp [sol, head, hN, F])
    | succ j ih =>
      intro hj t
      have hjN : j < N := hj
      have ih' : ev s c (T c r j q) = fun t => F t ⟨j, hjN⟩ :=
        funext fun t => by rw [ih (Nat.le_of_succ_le hj) t]; simp only [hjN, ↓reduceDIte]
      have h1 := hasDerivAt_ev_T s c r j q t
      rw [ih'] at h1
      have := h1.unique (hasDerivAt_flow_coord N r Y t ⟨j, hjN⟩)
      linear_combination this
  intro t
  simpa using key N le_rfl t

/-! ### Sampling and limits -/

/-- In a finite-dimensional space, a family of linear functionals with zero common kernel has a
finite subfamily with zero common kernel. -/
theorem exists_finset_separating {V T : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ev : T → Module.Dual ℂ V) (h : ∀ v, (∀ t, ev t v = 0) → v = 0) :
    ∃ s : Finset T, ∀ v, (∀ t ∈ s, ev t v = 0) → v = 0 := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨∅, fun v _ => h v fun t => (IsEmpty.false t).elim⟩
  have htop : Submodule.span ℂ (Set.range ev) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    obtain ⟨v, rfl⟩ := (Module.evalEquiv ℂ V).surjective f
    apply hf0
    have : v = 0 := h v fun t => by
      have := hle (Submodule.subset_span ⟨t, rfl⟩)
      simpa using this
    simp [this]
  let bas := Module.finBasis ℂ (Module.Dual ℂ V)
  have hmem : ∀ i, ∃ S : Finset (Module.Dual ℂ V), ↑S ⊆ Set.range ev ∧
      bas i ∈ Submodule.span ℂ (S : Set (Module.Dual ℂ V)) :=
    fun i => Submodule.mem_span_finite_of_mem_span (htop ▸ Submodule.mem_top)
  choose S hSsub hSmem using hmem
  have hpre : ∀ φ ∈ Finset.univ.biUnion S, ∃ t, ev t = φ := fun φ hφ => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hφ
    exact hSsub i hi
  choose! τ hτ using hpre
  refine ⟨(Finset.univ.biUnion S).image τ, fun v hv => ?_⟩
  have hall : ∀ φ : Module.Dual ℂ V, φ v = 0 := by
    intro φ
    have hφ : φ ∈ Submodule.span ℂ (↑(Finset.univ.biUnion S) : Set (Module.Dual ℂ V)) := by
      have hle : Submodule.span ℂ (Set.range bas) ≤
          Submodule.span ℂ (↑(Finset.univ.biUnion S) : Set (Module.Dual ℂ V)) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Submodule.span_mono (fun x hx => ?_) (hSmem i)
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
      exact hle (bas.span_eq ▸ Submodule.mem_top)
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      rw [← hτ φ hφ]
      exact hv _ (Finset.mem_image_of_mem _ hφ)
    | zero => simp
    | add φ ψ _ _ h1 h2 => simp [h1, h2]
    | smul a φ _ h1 => simp [h1]
  exact (Module.forall_dual_apply_eq_zero_iff ℂ v).mp hall

/-- A finite set of sampling points in a nonempty open set that determines `Y` from
`sol N r Y`. -/
theorem exists_sample (N : ℕ) (r : ℕ → ℂ) {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) :
    ∃ s : Finset ℝ, ↑s ⊆ I ∧ ∀ Y, (∀ t ∈ s, sol N r Y t = 0) → Y = 0 := by
  classical
  let evs : I → Module.Dual ℂ (Fin N → ℂ) := fun t =>
    (head N ∘L NormedSpace.exp (((t : ℝ) : ℂ) • bidiag N r)).toLinearMap
  obtain ⟨s, hs⟩ := exists_finset_separating evs
    (fun Y hY => eq_zero_of_sol_eq_zero hI hne fun t ht => hY ⟨t, ht⟩)
  refine ⟨s.image Subtype.val, ?_, fun Y hY => hs Y fun t ht => hY t (Finset.mem_image_of_mem _ ht)⟩
  intro t ht
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
  exact u.2

/-- The sampling operator `Y ↦ (sol N r Y t)_{t ∈ s}`. -/
def sample (N : ℕ) (r : ℕ → ℂ) (s : Finset ℝ) : (Fin N → ℂ) →L[ℂ] (s → ℂ) :=
  ContinuousLinearMap.pi fun t : s => head N ∘L NormedSpace.exp (((t : ℝ) : ℂ) • bidiag N r)

theorem sample_apply (N : ℕ) (r : ℕ → ℂ) (s : Finset ℝ) (Y : Fin N → ℂ) (t : s) :
    sample N r s Y t = sol N r Y t := rfl

theorem continuous_bidiag (N : ℕ) : Continuous (bidiag N) := by
  rw [continuous_clm_apply]
  intro Y
  refine continuous_pi fun j => ?_
  simp only [bidiag_apply]
  exact ((continuous_apply j.val).mul continuous_const).add continuous_const

theorem continuous_sol (N : ℕ) :
    Continuous (fun p : (ℕ → ℂ) × (Fin N → ℂ) × ℝ => sol N p.1 p.2.1 p.2.2) := by
  unfold sol
  refine (head N).continuous.comp (Continuous.clm_apply ?_ continuous_snd.fst)
  exact (continuous_exp_op N).comp
    ((Complex.continuous_ofReal.comp continuous_snd.snd).smul
      ((continuous_bidiag N).comp continuous_fst))

theorem continuous_sample (N : ℕ) (s : Finset ℝ) : Continuous (fun r => sample N r s) := by
  rw [continuous_clm_apply]
  intro Y
  refine continuous_pi fun t => ?_
  simp only [sample_apply]
  exact (continuous_sol N).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))

theorem exists_leftInverse_sample (N : ℕ) (r : ℕ → ℂ) (s : Finset ℝ)
    (hs : ∀ Y, (∀ t ∈ s, sol N r Y t = 0) → Y = 0) :
    ∃ L : (s → ℂ) →L[ℂ] (Fin N → ℂ), L ∘L sample N r s = ContinuousLinearMap.id ℂ _ := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (sample N r s).toLinearMap (by
    rw [LinearMap.ker_eq_bot']
    intro Y hY
    exact hs Y fun t ht => congrFun hY ⟨t, ht⟩)
  refine ⟨LinearMap.toContinuousLinearMap g, ?_⟩
  ext1 Y
  exact LinearMap.congr_fun hg Y

/-- **Limit lemma.** Let the roots converge, `r n → rlim` coordinatewise, and let `L` be a left
inverse of the sampling operator of `rlim` at a finite set `s`. If the samples of
`t ↦ sol N (r n) (Y n) t` at `s` converge to `z`, then `Y n → L z`. -/
theorem tendsto_of_sample {N : ℕ} {r : ℕ → ℕ → ℂ} {rlim : ℕ → ℂ} (hr : Tendsto r atTop (𝓝 rlim))
    {s : Finset ℝ} (L : (s → ℂ) →L[ℂ] (Fin N → ℂ))
    (hL : L ∘L sample N rlim s = ContinuousLinearMap.id ℂ _)
    {Y : ℕ → Fin N → ℂ} {z : s → ℂ}
    (hz : Tendsto (fun n => sample N (r n) s (Y n)) atTop (𝓝 z)) :
    Tendsto Y atTop (𝓝 (L z)) := by
  set A : ℕ → Op N := fun n => L ∘L sample N (r n) s with hA
  have hcont : Continuous (fun r' : ℕ → ℂ => L ∘L sample N r' s) := by
    rw [continuous_clm_apply]
    intro Y
    exact L.continuous.comp ((continuous_clm_apply.mp (continuous_sample N s)) Y)
  have hA1 : Tendsto A atTop (𝓝 1) := by
    have := (hcont.tendsto rlim).comp hr
    rw [hL] at this
    exact this
  have hinv : Tendsto (fun n => Ring.inverse (A n)) atTop (𝓝 1) := by
    have h := (NormedRing.inverse_continuousAt (1 : (Op N)ˣ)).tendsto.comp hA1
    simp only [Units.val_one, Ring.inverse_one] at h
    exact h
  have hunit : ∀ᶠ n in atTop, IsUnit (A n) :=
    hA1 (Units.isOpen.mem_nhds (by simp))
  have hAY : Tendsto (fun n => A n (Y n)) atTop (𝓝 (L z)) :=
    (L.continuous.tendsto z).comp hz
  have hlim : Tendsto (fun n => Ring.inverse (A n) (A n (Y n))) atTop (𝓝 ((1 : Op N) (L z))) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto ((1 : Op N), L z)).comp
      (hinv.prodMk_nhds hAY)
  refine (tendsto_congr' ?_).mp hlim
  filter_upwards [hunit] with n hn
  rw [← mul_apply_eq_comp (Ring.inverse (A n)), Ring.inverse_mul_cancel _ hn]
  rfl

/-- The coordinate expansion `sol N r Y t = ∑ᵢ Yᵢ sol N r eᵢ t`. -/
theorem sol_eq_sum (N : ℕ) (r : ℕ → ℂ) (Y : Fin N → ℂ) (t : ℝ) :
    sol N r Y t = ∑ i, Y i * sol N r (Pi.single i 1) t := by
  unfold sol
  conv_lhs => rw [pi_eq_sum_univ Y]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 3
  ext j
  simp [Pi.single_apply, eq_comm]

/-! ### The solution space -/

/-- The monomial exponential `t ↦ t^{q_j} e^{r_j t}`, where `q_j` is the number of `i < j` with
`r_i = r_j`. -/
def mono (r : ℕ → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ ((Finset.range j).filter fun i => r i = r j).card * Complex.exp (r j * t)

/-- `sol N r` as a linear map into functions. -/
def solLin (N : ℕ) (r : ℕ → ℂ) : (Fin N → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun Y := sol N r Y
  map_add' Y Z := by ext t; simp [sol]
  map_smul' a Y := by ext t; simp [sol]

theorem card_filter_lt_zeroCount (r : ℕ → ℂ) {j N : ℕ} (hj : j < N) :
    ((Finset.range j).filter fun i => r i = r j).card < zeroCount (fun i => r j - r i) N := by
  unfold zeroCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [hj], by simp⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hn.1.trans hj, by rw [hn.2, sub_self]⟩

theorem mono_mem_range (N : ℕ) (r : ℕ → ℂ) (j : Fin N) :
    mono r j ∈ LinearMap.range (solLin N r) := by
  obtain ⟨Y, hY⟩ := ev_eq_sol (Finset.univ : Finset Unit) (fun _ => r j)
    (fun _ => X ^ ((Finset.range j).filter fun i => r i = r j).card) N r (by
      intro k _
      rw [natDegree_X_pow]
      exact card_filter_lt_zeroCount r j.isLt)
  refine ⟨Y, funext fun t => ?_⟩
  change sol N r Y t = mono r j t
  rw [← hY t]
  simp [ev, mono]

/-- Within one fibre of `r`, the exponents `q_j` of `mono r j` increase strictly with `j`. -/
theorem card_filter_lt_of_lt (r : ℕ → ℂ) {k j : ℕ} (hkj : k < j) (hr : r k = r j) :
    ((Finset.range k).filter fun i => r i = r k).card <
      ((Finset.range j).filter fun i => r i = r j).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨k, by simp [hkj, hr], by simp⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hn.1.trans hkj, hn.2.trans hr⟩

/-- **Linear independence of the monomial exponentials** `mono r j`, `j < N`. -/
theorem mono_linearIndependent (N : ℕ) (r : ℕ → ℂ) :
    LinearIndependent ℂ (fun j : Fin N => mono r j) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  set q : ℕ → ℕ := fun j => ((Finset.range j).filter fun i => r i = r j).card with hq
  set S : Finset ℂ := Finset.univ.image fun k : Fin N => r k with hS
  let p : ℂ → ℂ[X] := fun c =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => r k = c), C (a k) * X ^ q k
  have hev : ∀ t, ev S id p t = 0 := by
    intro t
    have h0 := congrFun ha t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [← h0, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
      (g := fun k : Fin N => r k) (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    unfold ev
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul, id]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2.symm]
    simp only [mono, q]
    ring
  have hp := ev_eq_zero_of_forall S id (Set.injOn_id _) p hev (r j)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hcoeff := congrArg (fun P : ℂ[X] => P.coeff (q j)) hp
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro k hk hkj
    have hrk : r k = r j := (Finset.mem_filter.mp hk).2
    refine ite_eq_right_iff.mpr fun hqe => absurd hqe ?_
    intro hqe
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with h | h
    · exact (card_filter_lt_of_lt r h hrk).ne' hqe
    · exact (card_filter_lt_of_lt r h hrk.symm).ne hqe
  · intro hj
    exact (hj (by simp)).elim

theorem solLin_injective (N : ℕ) (r : ℕ → ℂ) : Function.Injective (solLin N r) :=
  (injective_iff_map_eq_zero _).mpr fun _ hY =>
    eq_zero_of_sol_eq_zero isOpen_univ Set.univ_nonempty fun t _ => congrFun hY t

/-- **The solution space.** The functions `t ↦ sol N r Y t` are exactly the linear combinations
of the monomial exponentials `mono r j`, `j < N`. -/
theorem range_solLin (N : ℕ) (r : ℕ → ℂ) :
    LinearMap.range (solLin N r) = Submodule.span ℂ (Set.range fun j : Fin N => mono r j) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact mono_mem_range N r j
  · rw [finrank_span_eq_card (mono_linearIndependent N r), Fintype.card_fin,
      LinearMap.finrank_range_of_inj (solLin_injective N r), Module.finrank_fin_fun]

theorem sol_eq_sum_mono (N : ℕ) (r : ℕ → ℂ) (Y : Fin N → ℂ) :
    ∃ b : Fin N → ℂ, ∀ t, sol N r Y t = ∑ j, b j * mono r j t := by
  have hY : solLin N r Y ∈ Submodule.span ℂ (Set.range fun j : Fin N => mono r j) := by
    rw [← range_solLin]
    exact ⟨Y, rfl⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hY
  refine ⟨b, fun t => ?_⟩
  have := congrFun hb t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this.symm

/-! ### Roots of a shape -/

/-- The roots of the shape `d`: the index `finSigmaFinEquiv ⟨k, a⟩` (`a ≤ d k`) carries the root
`c k`, so that `c k` occurs `d k + 1` times among the first `∑ₖ (d k + 1)` roots; all later roots
are `0`. -/
def shapeRoots {α : Type*} [Zero α] {m : ℕ} (d : Fin m → ℕ) (c : Fin m → α) (i : ℕ) : α :=
  if h : i < ∑ k, (d k + 1) then c ((finSigmaFinEquiv (n := fun k => d k + 1)).symm ⟨i, h⟩).1
  else 0

theorem shapeRoots_finSigmaFinEquiv {α : Type*} [Zero α] {m : ℕ} (d : Fin m → ℕ)
    (c : Fin m → α) (k : Fin m) (a : Fin (d k + 1)) :
    shapeRoots d c (finSigmaFinEquiv (n := fun k => d k + 1) ⟨k, a⟩ : ℕ) = c k := by
  have h := (finSigmaFinEquiv (n := fun k => d k + 1) ⟨k, a⟩).is_lt
  simp only [shapeRoots, h, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

theorem shapeRoots_mem {α : Type*} [Zero α] {m : ℕ} (d : Fin m → ℕ) (c : Fin m → α) {i : ℕ}
    (hi : i < ∑ k, (d k + 1)) : ∃ k, shapeRoots d c i = c k :=
  ⟨((finSigmaFinEquiv (n := fun k => d k + 1)).symm ⟨i, hi⟩).1, by simp only [shapeRoots, hi, ↓reduceDIte]⟩

theorem shapeRoots_comp {α β : Type*} [Zero α] [Zero β] {m : ℕ} (d : Fin m → ℕ) (c : Fin m → α)
    (g : α → β) (hg : g 0 = 0) (i : ℕ) : shapeRoots d (fun k => g (c k)) i = g (shapeRoots d c i) := by
  unfold shapeRoots
  split_ifs
  · rfl
  · exact hg.symm

theorem zeroCount_shapeRoots_ge {m : ℕ} (d : Fin m → ℕ) (c : Fin m → ℂ) (k : Fin m) :
    d k + 1 ≤ zeroCount (fun i => c k - shapeRoots d c i) (∑ k, (d k + 1)) := by
  classical
  unfold zeroCount
  let emb : Fin (d k + 1) → ℕ := fun a => (finSigmaFinEquiv (n := fun k => d k + 1) ⟨k, a⟩ : ℕ)
  have hinj : Function.Injective emb := by
    intro a b h
    have := (finSigmaFinEquiv (n := fun k => d k + 1)).injective (Fin.ext h)
    simpa using this
  have hsub : Finset.univ.image emb ⊆
      (Finset.range (∑ k, (d k + 1))).filter fun i => c k - shapeRoots d c i = 0 := by
    intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_filter, Finset.mem_range, emb, Fin.is_lt, true_and,
      shapeRoots_finSigmaFinEquiv, sub_self]
  calc d k + 1 = (Finset.univ.image emb).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card hsub

/-- **Presentation for a shape.** If `deg (p k) ≤ d k`, then `ev univ c p` is the first coordinate
of a solution of the bidiagonal system with the roots of the shape `d`. -/
theorem ev_eq_sol_shape {m : ℕ} (d : Fin m → ℕ) (c : Fin m → ℂ) (p : Fin m → ℂ[X])
    (hp : ∀ k, (p k).natDegree ≤ d k) :
    ∃ Y, ∀ t, ev Finset.univ c p t = sol (∑ k, (d k + 1)) (shapeRoots d c) Y t :=
  ev_eq_sol _ c p _ _ fun k _ =>
    (Nat.lt_succ_of_le (hp k)).trans_le (zeroCount_shapeRoots_ge d c k)

theorem continuous_shapeRoots {m : ℕ} (d : Fin m → ℕ) :
    Continuous (fun c : Fin m → ℂ => (shapeRoots d c : ℕ → ℂ)) := by
  refine continuous_pi fun i => ?_
  by_cases h : i < ∑ k, (d k + 1)
  · simp only [shapeRoots, h, ↓reduceDIte]
    exact continuous_apply _
  · simp only [shapeRoots, h, ↓reduceDIte]
    exact continuous_const

end Langlands.Analysis.PolyExpLimit
