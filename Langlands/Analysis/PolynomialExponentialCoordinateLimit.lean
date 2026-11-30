import Langlands.Analysis.PolynomialExponentialLimitStatement
import Mathlib.MeasureTheory.Function.L2Space

/-! # Limits of polynomial exponential functions on a real vector space without topology

Lapid's Lemma 1 (2011, §4, p.316) is stated on a finite-dimensional normed space. This module
transports it to a finite-dimensional real vector space `V` without topology, such as the real
cocharacter space `V T`, through a linear isomorphism `ℝʳ ≃ V`, for exponents whose real parts lie
in a finite set of real linear forms and whose imaginary parts are bounded by a fixed function.

* `isCompact_setOf_re_mem_im_le`: in coordinates, the exponents with real part in a finite set
  and bounded imaginary part form a compact set.
* `exists_polyExp_of_tendsto_on_cone`: a pointwise limit on a translated cone
  `{v : c < a v for all a ∈ s}` of such functions is again of this form, with the same count `l`.
* `tendsto_integral_mul_conj_of_eLpNorm`: inner products `∫ u ū'` are continuous for convergence
  in `L²`. -/

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Langlands.Analysis

section Coordinates

variable {r : ℕ}

/-- The set of continuous linear maps `μ : ℝʳ → ℂ` whose real part is `a ∘ φ` for some `a` in a
finite set `A₀` and whose imaginary part is bounded by `bound ∘ φ` is compact. -/
theorem isCompact_setOf_re_mem_im_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : (Fin r → ℝ) →ₗ[ℝ] V) (A₀ : Finset (V →ₗ[ℝ] ℝ)) (bound : V → ℝ) :
    IsCompact {μ : (Fin r → ℝ) →L[ℝ] ℂ |
      (∃ a ∈ A₀, ∀ y, (μ y).re = a (φ y)) ∧ ∀ y, |(μ y).im| ≤ bound (φ y)} := by
  set K := {μ : (Fin r → ℝ) →L[ℝ] ℂ |
      (∃ a ∈ A₀, ∀ y, (μ y).re = a (φ y)) ∧ ∀ y, |(μ y).im| ≤ bound (φ y)}
  have hclosed : IsClosed K := by
    have h1 : IsClosed {μ : (Fin r → ℝ) →L[ℝ] ℂ | ∃ a ∈ A₀, ∀ y, (μ y).re = a (φ y)} := by
      have : {μ : (Fin r → ℝ) →L[ℝ] ℂ | ∃ a ∈ A₀, ∀ y, (μ y).re = a (φ y)} =
          ⋃ a ∈ A₀, ⋂ y, {μ : (Fin r → ℝ) →L[ℝ] ℂ | (μ y).re = a (φ y)} := by
        ext μ; simp
      rw [this]
      refine isClosed_biUnion_finset fun a _ => isClosed_iInter fun y => ?_
      exact isClosed_eq (Complex.continuous_re.comp (ContinuousLinearMap.apply ℝ ℂ y).continuous)
        continuous_const
    have h2 : IsClosed {μ : (Fin r → ℝ) →L[ℝ] ℂ | ∀ y, |(μ y).im| ≤ bound (φ y)} := by
      have : {μ : (Fin r → ℝ) →L[ℝ] ℂ | ∀ y, |(μ y).im| ≤ bound (φ y)} =
          ⋂ y, {μ : (Fin r → ℝ) →L[ℝ] ℂ | |(μ y).im| ≤ bound (φ y)} := by
        ext μ; simp
      rw [this]
      refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
      exact (Complex.continuous_im.comp (ContinuousLinearMap.apply ℝ ℂ y).continuous).abs
    exact h1.inter h2
  -- a bound on the values at the standard basis vectors
  set M : Fin r → ℝ := fun i => ∑ a ∈ A₀, |a (φ (Pi.single i 1))| + |bound (φ (Pi.single i 1))|
  have hMi : ∀ μ ∈ K, ∀ i, ‖μ (Pi.single i 1)‖ ≤ M i := by
    rintro μ ⟨⟨a, ha, hre⟩, him⟩ i
    have h1 : |(μ (Pi.single i 1)).re| ≤ ∑ a ∈ A₀, |a (φ (Pi.single i 1))| := by
      rw [hre]
      exact Finset.single_le_sum (f := fun a : V →ₗ[ℝ] ℝ => |a (φ (Pi.single i 1))|)
        (fun _ _ => abs_nonneg _) ha
    have h2 : |(μ (Pi.single i 1)).im| ≤ |bound (φ (Pi.single i 1))| :=
      (him _).trans (le_abs_self _)
    calc ‖μ (Pi.single i 1)‖ ≤ |(μ (Pi.single i 1)).re| + |(μ (Pi.single i 1)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ M i := add_le_add h1 h2
  have hbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨∑ i, M i, fun μ hμ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hMi μ hμ i)) fun y => ?_
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin r → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ‖μ y‖ = ‖∑ i, y i • μ (Pi.single i 1)‖ := by
          conv_lhs => rw [hy]
          simp [map_sum, map_smul]
      _ ≤ ∑ i, ‖y i • μ (Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖y‖ * M i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm y i) (hMi μ hμ i) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ i, M i) * ‖y‖ := by rw [← Finset.mul_sum, mul_comm]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

end Coordinates

/-- **Pointwise limits on a translated cone (Lapid 2011, Lemma 1, in coordinates).**

Let `V` be a finite-dimensional real vector space, `A₀` a finite set of real linear forms,
`bound : V → ℝ`, and `U = {v : c < a v for all a ∈ s}` for a finite set `s` of real linear forms.
If every `f n` agrees on `U` with a polynomial exponential function with at most `l` exponents
counted with multiplicity, whose exponents have real parts in `A₀` and imaginary parts bounded by
`bound`, and `f n → g` pointwise on `U`, then `g` agrees on `U` with such a function. -/
theorem exists_polyExp_of_tendsto_on_cone (hLemma : PolynomialExponentialLimitStatement)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (A₀ : Finset (V →ₗ[ℝ] ℝ)) (bound : V → ℝ) (l : ℕ) (s : Finset (V →ₗ[ℝ] ℝ)) (c : ℝ)
    (f : ℕ → V → ℂ) (g : V → ℂ)
    (hf : ∀ n, ∃ (p : ℕ) (lam : Fin p → V →ₗ[ℝ] ℂ) (deg : Fin p → ℕ) (P : Fin p → V → ℂ),
      (∀ j, ∃ a ∈ A₀, ∀ v, (lam j v).re = a v) ∧ (∀ j v, |(lam j v).im| ≤ bound v) ∧
      (∀ j, P j ∈ Langlands.Global.polynomialFunctions V (deg j)) ∧ ∑ j, (deg j + 1) ≤ l ∧
      ∀ v, (∀ a ∈ s, c < a v) → f n v = ∑ j, P j v * Complex.exp (lam j v))
    (hlim : ∀ v, (∀ a ∈ s, c < a v) → Tendsto (fun n => f n v) atTop (𝓝 (g v))) :
    ∃ (p : ℕ) (lam : Fin p → V →ₗ[ℝ] ℂ) (deg : Fin p → ℕ) (P : Fin p → V → ℂ),
      (∀ j, ∃ a ∈ A₀, ∀ v, (lam j v).re = a v) ∧ (∀ j v, |(lam j v).im| ≤ bound v) ∧
      (∀ j, P j ∈ Langlands.Global.polynomialFunctions V (deg j)) ∧ ∑ j, (deg j + 1) ≤ l ∧
      ∀ v, (∀ a ∈ s, c < a v) → g v = ∑ j, P j v * Complex.exp (lam j v) := by
  -- coordinates
  set r := Module.finrank ℝ V
  let φ : (Fin r → ℝ) ≃ₗ[ℝ] V := (Module.finBasis ℝ V).equivFun.symm
  set U : Set (Fin r → ℝ) := {y | ∀ a ∈ s, c < a (φ y)} with hUdef
  by_cases hne : U.Nonempty
  swap
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, by simp, fun v hv => ?_⟩
    exact absurd ⟨φ.symm v, by simpa [hUdef] using hv⟩ hne
  have hUopen : IsOpen U := by
    have : U = ⋂ a ∈ s, {y | c < (a.comp φ.toLinearMap) y} := by
      ext y; simp [hUdef]
    rw [this]
    exact isOpen_biInter_finset fun a _ =>
      isOpen_lt continuous_const (a.comp φ.toLinearMap).continuous_of_finiteDimensional
  set A' : Set ((Fin r → ℝ) →ₗ[ℝ] ℂ) :=
    {μ | (∃ a ∈ A₀, ∀ y, (μ y).re = a (φ y)) ∧ ∀ y, |(μ y).im| ≤ bound (φ y)} with hA'def
  have hA'c : IsCompact (LinearMap.toContinuousLinearMap '' A') := by
    have : LinearMap.toContinuousLinearMap '' A' = {μ : (Fin r → ℝ) →L[ℝ] ℂ |
        (∃ a ∈ A₀, ∀ y, (μ y).re = a (φ y)) ∧ ∀ y, |(μ y).im| ≤ bound (φ y)} := by
      ext μ
      constructor
      · rintro ⟨μ', hμ', rfl⟩
        simpa [hA'def, LinearMap.coe_toContinuousLinearMap'] using hμ'
      · intro hμ
        refine ⟨(μ : (Fin r → ℝ) →ₗ[ℝ] ℂ), ?_, ?_⟩
        · simpa [hA'def] using hμ
        · ext y; simp
    rw [this]
    exact isCompact_setOf_re_mem_im_le φ.toLinearMap A₀ bound
  choose p lam deg P hre him hP hdeg heq using hf
  set f' : ℕ → (Fin r → ℝ) → ℂ := fun n y => ∑ j, P n j (φ y) * Complex.exp (lam n j (φ y))
  have hf' : ∀ n, IsPolyExpWithin A' l (f' n) := fun n =>
    ⟨p n, fun j => (lam n j).comp φ.toLinearMap, deg n, fun j y => P n j (φ y),
      fun j => ⟨by
        obtain ⟨a, ha, h⟩ := hre n j
        exact ⟨a, ha, fun y => h (φ y)⟩, fun y => him n j (φ y)⟩,
      fun j => Langlands.Global.polynomialFunctions_comp_linear φ.toLinearMap (hP n j), hdeg n,
      fun y => rfl⟩
  have hlim' : ∀ y ∈ U, Tendsto (fun n => f' n y) atTop (𝓝 (g (φ y))) := by
    intro y hy
    refine (hlim (φ y) hy).congr fun n => ?_
    exact heq n (φ y) hy
  obtain ⟨G, ⟨m, μ, d, Q, hμ, hQ, hd, hG⟩, -, hgG⟩ :=
    hLemma (Fin r → ℝ) A' hA'c l f' hf' U hUopen hne (fun y => g (φ y)) hlim'
  refine ⟨m, fun k => (μ k).comp φ.symm.toLinearMap, d, fun k v => Q k (φ.symm v),
    fun k => ?_, fun k v => ?_,
    fun k => Langlands.Global.polynomialFunctions_comp_linear φ.symm.toLinearMap (hQ k), hd,
    fun v hv => ?_⟩
  · obtain ⟨⟨a, ha, h⟩, -⟩ := hμ k
    exact ⟨a, ha, fun v => by simpa using h (φ.symm v)⟩
  · simpa using (hμ k).2 (φ.symm v)
  · have hv' : φ.symm v ∈ U := by simpa [hUdef] using hv
    have := hgG (φ.symm v) hv'
    simp only [LinearEquiv.apply_symm_apply] at this
    rw [this, hG]
    rfl

/-- **Continuity of `∫ u ū'` for convergence in `L²`.** If `u n → u₀` and `v n → v₀` in `L²`, then
`∫ u n · conj (v n) → ∫ u₀ · conj v₀`. -/
theorem tendsto_integral_mul_conj_of_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : ℕ → α → ℂ} {u₀ v₀ : α → ℂ} (hu : ∀ n, MemLp (u n) 2 μ) (hu₀ : MemLp u₀ 2 μ)
    (hv : ∀ n, MemLp (v n) 2 μ) (hv₀ : MemLp v₀ 2 μ)
    (hul : Tendsto (fun n => eLpNorm (fun q => u n q - u₀ q) 2 μ) atTop (𝓝 0))
    (hvl : Tendsto (fun n => eLpNorm (fun q => v n q - v₀ q) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q, u n q * (starRingEnd ℂ) (v n q) ∂μ) atTop
      (𝓝 (∫ q, u₀ q * (starRingEnd ℂ) (v₀ q) ∂μ)) := by
  have key : ∀ {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      ∫ q, f q * (starRingEnd ℂ) (g q) ∂μ = inner ℂ (hg.toLp g) (hf.toLp f) := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with q hfq hgq
    rw [hfq, hgq, RCLike.inner_apply, mul_comm]
  have hL : ∀ {w : ℕ → α → ℂ} {w₀ : α → ℂ} (hw : ∀ n, MemLp (w n) 2 μ) (hw₀ : MemLp w₀ 2 μ),
      Tendsto (fun n => eLpNorm (fun q => w n q - w₀ q) 2 μ) atTop (𝓝 0) →
      Tendsto (fun n => (hw n).toLp (w n)) atTop (𝓝 (hw₀.toLp w₀)) := by
    intro w w₀ hw hw₀ hl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : ∀ n, ‖(hw n).toLp (w n) - hw₀.toLp w₀‖ =
        (eLpNorm (fun q => w n q - w₀ q) 2 μ).toReal := by
      intro n
      rw [← MemLp.toLp_sub (hw n) hw₀, Lp.norm_toLp]
      rfl
    simp_rw [this]
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  simp_rw [key (hu _) (hv _), key hu₀ hv₀]
  exact (hL hv hv₀ hvl).inner (hL hu hu₀ hul)

end Langlands.Analysis
