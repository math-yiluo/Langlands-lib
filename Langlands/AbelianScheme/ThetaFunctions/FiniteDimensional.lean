import Langlands.AbelianScheme.ThetaFunctions.Basic
import Langlands.Analysis.SeveralComplex.HigherOrderSchwarz
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Spaces of theta functions are finite dimensional

For a theta function `f` of `H`, the weight `‖f z‖ exp (-π/2 H(z, z))` is `Λ`-periodic, hence
bounded by its supremum `S` over a bounded fundamental domain. If all iterated derivatives of
`f` of order `< k` vanish at `0`, Schwarz's lemma of order `k` on complex lines through `0`
bounds the weight by `S exp (2 π C R²) 2^{-k}`, where `R` bounds the fundamental domain and
`C` bounds `H`. For `k` large this is at most `S / 2`, so `S = 0` and `f = 0`. Hence the jet map
`f ↦ (iteratedFDeriv m f 0)_{m < k}` is injective on the space of theta functions, which is
therefore finite dimensional. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.AbelianScheme

open Complex Filter Metric Langlands.Analysis.SeveralComplex
open scoped Real Topology Nat

/-- Schwarz's lemma of order `k` along a complex line through `0`: if the iterated derivatives
of an entire function `f` of order `< k` vanish at `0` on diagonals and `‖f (μ • v)‖ ≤ M` for
`‖μ‖ = 1`, then `‖f (μ • v)‖ ≤ M ‖μ‖^k` for `‖μ‖ ≤ 1`. -/
theorem norm_le_mul_norm_pow_of_iteratedFDeriv_eq_zero {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) {k : ℕ}
    (hvan : ∀ m < k, ∀ v, iteratedFDeriv ℂ m f 0 (fun _ => v) = 0) (v : Fin d → ℂ) {M : ℝ}
    (hM : ∀ μ : ℂ, ‖μ‖ = 1 → ‖f (μ • v)‖ ≤ M) {μ : ℂ} (hμ : ‖μ‖ ≤ 1) :
    ‖f (μ • v)‖ ≤ M * ‖μ‖ ^ k := by
  set L : ℂ →L[ℂ] (Fin d → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v with hL
  set g : ℂ → ℂ := f ∘ L with hg
  have hgd : Differentiable ℂ g := hf.comp L.differentiable
  have hgμ : ∀ μ : ℂ, g μ = f (μ • v) := fun μ => rfl
  have hderiv : ∀ m : ℕ, iteratedDeriv m g 0 = iteratedFDeriv ℂ m f 0 (fun _ => v) := by
    intro m
    rw [iteratedDeriv_eq_iteratedFDeriv, hg,
      L.iteratedFDeriv_comp_right (contDiff_of_differentiable hf m) 0 le_rfl]
    simp [hL]
  have hs : ∀ᶠ μ in 𝓝 (0 : ℂ), HasSum
      (fun m => μ ^ m • ((m ! : ℂ)⁻¹ • iteratedDeriv m g 0)) (g μ) := by
    refine Eventually.of_forall fun μ => ?_
    have := Complex.hasSum_taylorSeries_of_entire hgd 0 μ
    simp only [sub_zero] at this
    convert this using 2 with m
    rw [smul_comm]
  have ha : ∀ m < k, ((m ! : ℂ)⁻¹ • iteratedDeriv m g 0) = 0 := by
    intro m hm
    rw [hderiv, hvan m hm, smul_zero]
  have hMg : ∀ μ ∈ sphere (0 : ℂ) 1, ‖g μ‖ ≤ M := by
    intro μ hμ
    exact hM μ (by simpa using hμ)
  have := norm_le_mul_norm_pow_of_hasSum hs ha hgd.differentiableOn hMg hμ
  rwa [hgμ] at this

/-- Every point of `ℂ^d` is the sum of a point of norm at most `R` and a lattice vector. -/
theorem exists_forall_exists_norm_le_add_mem {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ R : ℝ, ∀ z : Fin d → ℂ, ∃ y u : Fin d → ℂ, u ∈ Λ ∧ z = y + u ∧ ‖y‖ ≤ R := by
  have := ZLattice.module_free ℝ Λ
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (ZSpan.fundamentalDomain_isBounded b)
  refine ⟨R, fun z => ⟨ZSpan.fract b z, ZSpan.floor b z, ?_, ?_,
    hR _ (ZSpan.fract_mem_fundamentalDomain b z)⟩⟩
  · exact (show Submodule.span ℤ (Set.range b) = Λ from
      Module.Basis.ofZLatticeBasis_span ..).le (ZSpan.floor b z).2
  · rw [ZSpan.fract_apply, sub_add_cancel]

namespace ThetaForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)} (H : ThetaForm Λ)

/-- The weight `‖f z‖ exp (-π/2 H(z, z))`, which is periodic for a theta function `f`. -/
def weight (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℝ :=
  ‖f z‖ * Real.exp (-(π / 2 * (H z z).re))

theorem norm_factor (u z : Fin d → ℂ) :
    ‖H.factor u z‖ = Real.exp (π * (H z u).re + π / 2 * (H u u).re) := by
  rw [factor, Complex.norm_exp]
  congr 1
  simp [mul_re]

theorem weight_add {f : (Fin d → ℂ) → ℂ} (hf : f ∈ H.thetaSpace) (z : Fin d → ℂ)
    {u : Fin d → ℂ} (hu : u ∈ Λ) : H.weight f (z + u) = H.weight f z := by
  rw [weight, weight, hf.2 u hu z, norm_mul, H.norm_factor, mul_comm (Real.exp _), mul_assoc,
    ← Real.exp_add, H.map_add_left, H.map_add_right, H.map_add_right, add_re, add_re, add_re,
    H.re_symm u z]
  congr 2
  ring

theorem weight_nonneg (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : 0 ≤ H.weight f z :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem continuous_weight {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    Continuous (H.weight f) :=
  hf.norm.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_re.comp H.continuous_self)).neg))

theorem norm_eq_weight_mul (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    ‖f z‖ = H.weight f z * Real.exp (π / 2 * (H z z).re) := by
  rw [weight, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- A theta function of `H` whose iterated derivatives of order `< k` vanish at `0` is zero, for
some `k` depending only on `H`. -/
theorem exists_eq_zero_of_iteratedFDeriv_eq_zero [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ k : ℕ, ∀ f ∈ H.thetaSpace,
      (∀ m < k, ∀ v, iteratedFDeriv ℂ m f 0 (fun _ => v) = 0) → f = 0 := by
  obtain ⟨R, hR⟩ := exists_forall_exists_norm_le_add_mem Λ
  obtain ⟨C, hC0, hC⟩ := H.exists_bound
  set K := Real.exp (2 * π * C * R ^ 2) with hK
  have hK0 : 0 < K := Real.exp_pos _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * K))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hKk : K * (1 / 2) ^ k ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hk
    nlinarith
  refine ⟨k, fun f hf hvan => ?_⟩
  set w := H.weight f
  have hwc : Continuous w := H.continuous_weight hf.1.continuous
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Fin d → ℂ) R).exists_bound_of_continuousOn
    hwc.continuousOn
  have hwM : ∀ z, w z ≤ M₀ := by
    intro z
    obtain ⟨y, u, hu, rfl, hy⟩ := hR z
    rw [show w (y + u) = w y from H.weight_add hf y hu]
    exact (le_abs_self _).trans (hM₀ y (by simpa using hy))
  have hbdd : BddAbove (Set.range w) := ⟨M₀, by rintro _ ⟨z, rfl⟩; exact hwM z⟩
  set S := ⨆ z, w z with hS
  have hwS : ∀ z, w z ≤ S := fun z => le_ciSup hbdd z
  have hS0 : 0 ≤ S := (H.weight_nonneg f 0).trans (hwS 0)
  -- the Schwarz bound on the ball of radius `R`
  have hsmall : ∀ y : Fin d → ℂ, ‖y‖ ≤ R → w y ≤ S * K * (1 / 2) ^ k := by
    intro y hy
    have hM : ∀ μ : ℂ, ‖μ‖ = 1 → ‖f (μ • ((2 : ℂ) • y))‖ ≤ S * K := by
      intro μ hμ
      set x := μ • ((2 : ℂ) • y)
      have hx : ‖x‖ ≤ 2 * R := by
        rw [norm_smul, norm_smul, hμ, one_mul, norm_ofNat]
        linarith
      rw [H.norm_eq_weight_mul]
      refine mul_le_mul (hwS x) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hS0
      have h1 : (H x x).re ≤ C * ‖x‖ * ‖x‖ := (re_le_norm _).trans (hC x x)
      have h2 : ‖x‖ * ‖x‖ ≤ (2 * R) * (2 * R) :=
        mul_le_mul hx hx (norm_nonneg _) ((norm_nonneg _).trans hx)
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h2 hC0]
    have hsch := norm_le_mul_norm_pow_of_iteratedFDeriv_eq_zero hf.1 hvan ((2 : ℂ) • y) hM
      (μ := 1 / 2) (by norm_num)
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at hsch
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hnorm] at hsch
    calc w y = ‖f y‖ * Real.exp (-(π / 2 * (H y y).re)) := rfl
      _ ≤ ‖f y‖ * 1 := by
          gcongr
          rw [Real.exp_le_one_iff, neg_nonpos]
          exact mul_nonneg (by positivity) (H.self_re_nonneg y)
      _ ≤ S * K * (1 / 2) ^ k := by rw [mul_one]; exact hsch
  have hhalf : ∀ z, w z ≤ S / 2 := by
    intro z
    obtain ⟨y, u, hu, rfl, hy⟩ := hR z
    rw [show w (y + u) = w y from H.weight_add hf y hu]
    refine (hsmall y hy).trans ?_
    rw [mul_assoc]
    nlinarith
  have hSle : S ≤ S / 2 := ciSup_le hhalf
  have hS : S = 0 := by linarith
  funext z
  have hw0 : w z = 0 := le_antisymm (hS ▸ hwS z) (H.weight_nonneg f z)
  have := H.norm_eq_weight_mul f z
  rw [show H.weight f z = w z from rfl, hw0, zero_mul, norm_eq_zero] at this
  exact this

/-- The jets of order `< k` at `0`, evaluated on tuples of standard basis vectors. -/
def jet (k : ℕ) : H.thetaSpace →ₗ[ℂ] ((m : Fin k) → (Fin m → Fin d) → ℂ) where
  toFun f m r := iteratedFDeriv ℂ m (f : (Fin d → ℂ) → ℂ) 0 (fun i => Pi.single (r i) 1)
  map_add' f g := by
    funext m r
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [iteratedFDeriv_add_apply ((contDiff_of_differentiable f.2.1 m).contDiffAt)
      ((contDiff_of_differentiable g.2.1 m).contDiffAt)]
    rfl
  map_smul' c f := by
    funext m r
    simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [iteratedFDeriv_const_smul_apply ((contDiff_of_differentiable f.2.1 m).contDiffAt)]
    rfl

/-- The space of theta functions of a positive definite form is finite dimensional. -/
theorem finiteDimensional_thetaSpace [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    FiniteDimensional ℂ H.thetaSpace := by
  obtain ⟨k, hk⟩ := H.exists_eq_zero_of_iteratedFDeriv_eq_zero
  refine FiniteDimensional.of_injective (H.jet k) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hzero : ∀ m < k, iteratedFDeriv ℂ m (f : (Fin d → ℂ) → ℂ) 0 = 0 := by
    intro m hm
    have hm' := congrFun (congrFun hf ⟨m, hm⟩)
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    refine Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ (Fin d)) fun r => ?_
    simpa [jet] using hm' r
  have := hk f f.2 fun m hm v => by rw [hzero m hm]; rfl
  exact Subtype.ext this

end ThetaForm

end Langlands.AbelianScheme
