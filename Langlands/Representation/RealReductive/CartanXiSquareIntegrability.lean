import Langlands.Representation.RealReductive.CartanShellDecay
import Mathlib.MeasureTheory.Function.L2Space

/-! # Square integrability from a strict Cartan exponent -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open Langlands.LinearLieGroup

universe u v z

private theorem memLp_two_of_shell_bounds {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] {μ : Measure T} {f : T → E} (hf : AEStronglyMeasurable f μ)
    {a b C D : ℝ} (hgap : a < 2 * b) (hC : 0 ≤ C)
    (S : ℕ → Set T) (hS : ∀ j, MeasurableSet (S j)) (hcover : ⋃ j, S j = univ)
    (hvol : ∀ j, μ (S j) ≤ ENNReal.ofReal (C * Real.exp (a * j)))
    (hdec : ∀ j x, x ∈ S j → ‖f x‖ ≤ D * Real.exp (-b * j)) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hf).mpr
    ⟨(continuous_pow 2).comp_aestronglyMeasurable hf.norm, ?_⟩
  change (∫⁻ x, ‖‖f x‖ ^ 2‖ₑ ∂μ) < ∞
  simp_rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  let bound (j : ℕ) := (D ^ 2 * C) * Real.exp ((a - 2 * b) * j)
  have hnonneg (j : ℕ) : 0 ≤ bound j := by dsimp [bound]; positivity
  have hsum : Summable bound := by
    have h := Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hgap)
    simpa only [bound, mul_comm (a - 2 * b)] using h.mul_left (D ^ 2 * C)
  have hshell (j : ℕ) :
      (∫⁻ x in S j, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (bound j) := by
    calc
      _ ≤ ∫⁻ _ in S j, ENNReal.ofReal ((D * Real.exp (-b * j)) ^ 2) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hS j)] with x hx
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hdec j x hx) 2)
      _ ≤ ENNReal.ofReal ((D * Real.exp (-b * j)) ^ 2) *
          ENNReal.ofReal (C * Real.exp (a * j)) := by
        rw [setLIntegral_const]
        exact mul_le_mul_of_nonneg_left (hvol j) zero_le
      _ = ENNReal.ofReal (bound j) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, ← Real.exp_nat_mul]
        congr 1
        dsimp [bound]
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
  calc
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) =
        ∫⁻ x in ⋃ j, S j, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
      rw [hcover, Measure.restrict_univ]
    _ ≤ ∑' j, ∫⁻ x in S j, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (bound j) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' j, bound j) := (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

private theorem exists_pow_mul_exp_neg_bound (q : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ q * Real.exp (-η * r) ≤ B := by
  refine ⟨q.factorial / η ^ q * Real.exp η, by positivity, fun r hr => ?_⟩
  have hfac : 0 < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hηq : 0 < η ^ q := pow_pos hη _
  have hp := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (η * (1 + r)) (by positivity) q)
  rw [mul_pow] at hp
  have hb : (1 + r) ^ q ≤ (q.factorial / η ^ q) * Real.exp (η * (1 + r)) := by
    rw [div_mul_eq_mul_div]
    refine (le_div_iff₀ hηq).mpr ?_
    calc
      _ = η ^ q * (1 + r) ^ q := mul_comm _ _
      _ ≤ Real.exp (η * (1 + r)) * q.factorial := hp
      _ = _ := by ring
  calc
    _ ≤ (q.factorial / η ^ q) * Real.exp (η * (1 + r)) * Real.exp (-η * r) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)

local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
local notation "K₀" => R.maximalCompact.subgroupOf R.zeroGroup

private theorem exists_neg_exponent_bound {n : ℕ} (α : Fin n → Module.Dual ℝ d.split)
    (lam : Module.Dual ℝ d.split)
    (hlam : ∀ H : d.split, (H : R.lieAlgebra) ∈ R.lieZeroGroup →
      (∀ i, 0 ≤ α i H) → H ≠ 0 → lam H < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : d.split, (H : R.lieAlgebra) ∈ R.lieZeroGroup →
      (∀ i, 0 ≤ α i H) → lam H ≤ -δ * ‖H‖ := by
  let : ProperSpace d.split := FiniteDimensional.proper ℝ _
  let C : Set d.split := {H | (H : R.lieAlgebra) ∈ R.lieZeroGroup ∧ ∀ i, 0 ≤ α i H}
  have hclosedChamber : IsClosed {H : d.split | ∀ i, 0 ≤ α i H} := by
    rw [show {H : d.split | ∀ i, 0 ≤ α i H} = ⋂ i, {H | 0 ≤ α i H} by ext H; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (α i).continuous_of_finiteDimensional
  have hC : IsClosed C :=
    (R.lieZeroGroup.closed_of_finiteDimensional.preimage continuous_subtype_val).inter hclosedChamber
  let S := C ∩ sphere 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).inter_left hC
  have hsmall : ∃ δ : ℝ, 0 < δ ∧ ∀ H ∈ S, lam H ≤ -δ := by
    by_cases hne : S.Nonempty
    · obtain ⟨H, hH, hmax⟩ := hS.exists_isMaxOn hne lam.continuous_of_finiteDimensional.continuousOn
      have hnorm : ‖H‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hH.2
      have hneg := hlam H hH.1.1 hH.1.2 (by intro h; simp [h] at hnorm)
      exact ⟨-lam H, neg_pos.mpr hneg, fun W hW => by simpa only [neg_neg, mem_ofPred_eq] using hmax hW⟩
    · exact ⟨1, zero_lt_one, fun H hH => False.elim (hne ⟨H, hH⟩)⟩
  obtain ⟨δ, hδ, hsmall⟩ := hsmall
  refine ⟨δ, hδ, fun H hH hc => ?_⟩
  by_cases hz : H = 0
  · simp [hz]
  have hnorm := norm_pos_iff.mpr hz
  have hw : ‖H‖⁻¹ • H ∈ S := by
    refine ⟨⟨R.lieZeroGroup.smul_mem _ hH, fun i => ?_⟩, ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hnorm.le) (hc i)
    · rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
  have h := hsmall _ hw
  rwa [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hnorm] at h

variable {E : Type z} [NormedAddCommGroup E]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- A polynomial times `sphericalXi` times an exponential whose exponent is strictly
negative on the nonzero closed Cartan chamber of `⁰G` is a square-integrable bound. -/
def CartanXiBoundMemLpTwoStatement {n : ℕ} (α : Fin n → Module.Dual ℝ d.split)
    (μ : Measure R.zeroGroup) (f : R.zeroGroup → E) : Prop :=
  have := ‹BorelSpace R.zeroGroup›;
  R.IsInnerType → μ.IsHaarMeasure →
  (∃ b : Module.Basis (Fin n) ℝ 𝔫,
    (∀ i, 0 < α i d.direction) ∧
    (∀ i (H : d.split), ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ =
      α i H • (b i : R.lieAlgebra)) ∧ (∀ H, 2 * d.rho H = ∑ i, α i H)) →
  AEStronglyMeasurable f μ →
  ∀ (C : ℝ) (q : ℕ) (lam : Module.Dual ℝ d.split), 0 ≤ C →
    (∀ H : d.split, (H : R.lieAlgebra) ∈ R.lieZeroGroup →
      (∀ i, 0 ≤ α i H) → H ≠ 0 → lam H < 0) →
    (∀ (H : d.split) (hH : (H : R.lieAlgebra) ∈ R.lieZeroGroup),
      (∀ i, 0 ≤ α i H) → ∀ k₁ k₂ : K₀,
        let g : R.zeroGroup := (k₁ : R.zeroGroup) *
          ⟨R.exp (H : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp hH⟩ * k₂
        ‖f g‖ ≤ C * (1 + ‖H‖) ^ q * sphericalXi d (g : G) * Real.exp (lam H)) →
    MemLp f 2 μ

theorem cartanXiBoundMemLpTwo {n : ℕ} (α : Fin n → Module.Dual ℝ d.split)
    (μ : Measure R.zeroGroup) (f : R.zeroGroup → E) :
    d.CartanXiBoundMemLpTwoStatement α μ f := by
  rintro hR hμ ⟨b, hpos, hroot, hρ⟩ hf C q lam hC hlam hbound
  let : μ.IsHaarMeasure := hμ
  let : T2Space G := R.t2Space
  obtain ⟨hcompact, hcover, hvol⟩ := d.cartanShellVolume hR b α hpos hroot hρ μ
  obtain ⟨δ, hδ, hδbound⟩ := d.exists_neg_exponent_bound α lam hlam
  obtain ⟨A₀, hA₀, hpoly⟩ := exists_pow_mul_exp_neg_bound q (show 0 < δ / 2 by positivity)
  let ρ := d.rho.toContinuousLinearMap
  let B := ‖ρ‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := (δ / 2) / B
  have hε : 0 < ε := by dsimp [ε]; positivity
  let c := 1 - min (ε / 2) (1 / 2)
  have hc : 0 < c := by dsimp [c]; linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
  have hc₁ : c < 1 := by dsimp [c]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hrate : 1 < c + ε := by dsimp [c]; linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  obtain ⟨V, hV, hVbound⟩ := hvol (1 + (c + ε)) (by linarith)
  obtain ⟨D, -, hDdec⟩ := d.cartanShellDecay hR b α hpos hroot (hcompact 0) c hc hc₁
  refine memLp_two_of_shell_bounds (D := C * A₀ * D) hf
    (show 1 + (c + ε) < 2 * (c + ε) by linarith)
    hV (d.cartanShell α)
    (fun j => (hcompact j).measurableSet) hcover hVbound ?_
  rintro j g ⟨H, hH, hch, hj, hj1, k₁, k₂, rfl⟩
  let g : R.zeroGroup := (k₁ : R.zeroGroup) *
    ⟨R.exp (H : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp hH⟩ * k₂
  have hjB : (j : ℝ) ≤ B * ‖H‖ := calc
    _ ≤ d.rho H := hj
    _ ≤ ‖ρ H‖ := le_abs_self _
    _ ≤ ‖ρ‖ * ‖H‖ := ρ.le_opNorm H
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg H)
  have hjδ : ε * j ≤ (δ / 2) * ‖H‖ := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    calc
      _ ≤ δ / 2 * (B * ‖H‖) := mul_le_mul_of_nonneg_left hjB (by positivity)
      _ = _ := (mul_left_comm (δ / 2) B ‖H‖).trans (mul_comm B _)
  have hlamexp := Real.exp_le_exp.mpr (hδbound H hH hch)
  have hsplit : Real.exp (-δ * ‖H‖) =
      Real.exp (-(δ / 2) * ‖H‖) * Real.exp (-(δ / 2) * ‖H‖) := by
    rw [← Real.exp_add]; congr 1; ring
  have hextra : (1 + ‖H‖) ^ q * Real.exp (lam H) ≤ A₀ * Real.exp (-ε * j) := by
    calc
      _ ≤ (1 + ‖H‖) ^ q * Real.exp (-δ * ‖H‖) :=
        mul_le_mul_of_nonneg_left hlamexp (by positivity)
      _ ≤ _ := by
        rw [hsplit, ← mul_assoc]
        exact mul_le_mul (hpoly _ (norm_nonneg H)) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_nonneg _) hA₀
  have hg : g ∈ d.cartanShell α j := by
    exact ⟨H, hH, hch, hj, hj1, k₁, k₂, rfl⟩
  change ‖f g‖ ≤ _
  calc
    _ ≤ C * (1 + ‖H‖) ^ q * sphericalXi d (g : G) * Real.exp (lam H) :=
      hbound H hH hch k₁ k₂
    _ = C * ((1 + ‖H‖) ^ q * Real.exp (lam H)) * sphericalXi d (g : G) := by ring
    _ ≤ C * (A₀ * Real.exp (-ε * j)) * (D * Real.exp (-c * j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hextra hC) (hDdec j g hg)
        (sphericalXi_pos d _).le (by positivity)
    _ = C * A₀ * D * Real.exp (-(c + ε) * j) := by
      rw [show -(c + ε) * (j : ℝ) = -ε * j + -c * j by ring, Real.exp_add]
      ring

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
