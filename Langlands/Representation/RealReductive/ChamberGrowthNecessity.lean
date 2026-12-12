import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.ChamberExpansionExponentComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Necessity of the leading-exponent bound for chamber growth -/

noncomputable section

open Filter
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

private theorem cartanLength_splitPartExp_smul (X : P.splitPart) {s : ℝ} (hs : 0 ≤ s) :
    R.cartanLength (P.splitPartExp (s • X) : G) = s * R.cartanLength (P.splitPartExp X : G) := by
  let Z : R.pSpace :=
    ⟨⟨X, P.splitPart_le X.property⟩, R.mem_pSpace.mpr (P.dagger_eq X X.property)⟩
  rw [show (P.splitPartExp X : G) = R.exp (Z : R.lieAlgebra) from P.coe_splitPartExp X,
    show (P.splitPartExp (s • X) : G) = R.exp ((s • Z : R.pSpace) : R.lieAlgebra) from
      P.coe_splitPartExp (s • X),
    R.cartanLength_exp_eq_sqrt_traceForm, R.cartanLength_exp_eq_sqrt_traceForm]
  simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show s * (s * involutionTraceForm R.dagger (X : 𝔸) (X : 𝔸)) / 2 =
    (s * s) * (involutionTraceForm R.dagger (X : 𝔸) (X : 𝔸) / 2) by ring,
    Real.sqrt_mul (mul_nonneg hs hs), Real.sqrt_mul_self hs]

private theorem exists_one_add_cartanLength_affineRay_le (T H : P.splitPart) :
    ∃ B > 0, ∀ t : ℝ, 0 ≤ t →
      1 + R.cartanLength (P.splitPartExp (T + t • H) : G) ≤ B * (1 + t) := by
  let c (s : ℝ) := R.cartanLength (P.splitPartExp ((1 - s) • T + s • H) : G)
  let i : P.splitPart →ₗ[ℝ] R.lieAlgebra :=
    P.splitPart.inclusion P.splitPart_le
  have hExp : Continuous (fun X : P.splitPart => (P.splitPartExp X : G)) :=
    R.continuous_exp.comp i.continuous_of_finiteDimensional
  have hc : Continuous c := (R.continuous_cartanLength_of_traceForm.comp hExp).comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).bddAbove_image hc.continuousOn
  refine ⟨1 + max B 0, by linarith [le_max_right B (0 : ℝ)], fun t ht => ?_⟩
  have ht' : 0 < 1 + t := by linarith
  let s := t / (1 + t)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht ht'.le, (div_le_iff₀ ht').2 (by linarith)⟩
  have hT : (1 + t) * (1 - s) = 1 := by
    dsimp [s]
    field_simp [ht'.ne']
    ring
  have hH : (1 + t) * s = t := by
    dsimp [s]
    field_simp [ht'.ne']
  have hray : T + t • H = (1 + t) • ((1 - s) • T + s • H) := by
    rw [smul_add, smul_smul, smul_smul, hT, hH, one_smul]
  have hcs : c s ≤ max B 0 := (hB ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  calc
    _ = 1 + (1 + t) * c s := by rw [hray, cartanLength_splitPartExp_smul _ ht'.le]
    _ ≤ 1 + (1 + t) * max B 0 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs ht'.le)
    _ ≤ (1 + max B 0) * (1 + t) := by linarith only [ht]

/-- A polynomial times an exponential bound uniform in both compact factors on the
closed chamber. -/
def HasClosedChamberGrowthBound (f : G → ℂ) (η : Module.Dual ℝ P.splitPart) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧
    ∀ H ∈ P.closedPositiveChamber, ∀ k₁ k₂ : R.maximalCompact,
      ‖f ((k₁ : G) * (P.splitPartExp H : G) * (k₂ : G))‖ ≤
        C * (1 + R.cartanLength (P.splitPartExp H : G)) ^ N * Real.exp (η H)

/-- A polynomial times an exponential bound on the closed chamber constrains the
real parts of the normalized leading exponents after subtraction of `ρ`. -/
theorem leadingExponents_sub_rho_le_of_closedChamber_bound
    (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)) {f : G → ℂ}
    (hE : E.IsChamberExpansion f) (hfin : E.HasFiniteLeadingExponents)
    {η : Module.Dual ℝ P.splitPart} (hgrowth : HasClosedChamberGrowthBound f η) :
    ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber, (ν H).re - P.rho H ≤ η H := by
  obtain ⟨C, N, hC, hbound⟩ := hgrowth
  let lam := η + P.rho
  suffices h : ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber,
      (ν H).re ≤ lam H by
    intro ν hν H hH
    exact sub_le_iff_le_add.mpr (h ν hν H hH)
  apply E.leadingExponents_le_of_affineRay_tendsto_zero hE hfin lam
  intro T H hH a m hm
  let δ := m - lam H
  have hδ : 0 < δ := sub_pos.mpr hm
  obtain ⟨B, hB, hlength⟩ := exists_one_add_cartanLength_affineRay_le T H
  let D := C * B ^ N * Real.exp (lam T + δ)
  have hExp : Tendsto (fun s : ℝ => s ^ N * Real.exp (-δ * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) δ hδ
  have hlim : Tendsto (fun t : ℝ => D * ((1 + t) ^ N * Real.exp (-δ * (1 + t)))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_id
    simpa only [Function.comp_apply, mul_zero] using (hExp.comp hshift).const_mul D
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_affineRay_mem_openPositiveChamber T H hH] with t ht htH
  let X := T + t • H
  have hX : X ∈ P.closedPositiveChamber := fun α hα => (htH α hα).le
  have hweight : P.rho X - m * t + η X = lam T + δ + (-δ * (1 + t)) := by
    simp only [X, map_add, map_smul, smul_eq_mul, lam, LinearMap.add_apply, δ]
    ring
  have hpoly : C * (1 + R.cartanLength (P.splitPartExp X : G)) ^ N ≤
      C * (B * (1 + t)) ^ N :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [R.cartanLength_nonneg (P.splitPartExp X : G)]) (hlength t ht) _) hC.le
  rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ ≤ Real.exp (P.rho X - m * t) *
        (C * (B * (1 + t)) ^ N * Real.exp (η X)) :=
      mul_le_mul_of_nonneg_left ((hbound X hX a.1 a.2).trans
        (mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _))) (Real.exp_nonneg _)
    _ = C * B ^ N * (1 + t) ^ N * Real.exp (P.rho X - m * t + η X) := by
      rw [mul_pow, Real.exp_add]
      ring
    _ = _ := by
      rw [hweight, Real.exp_add]
      dsimp only [D]
      ring

end Langlands.RealReductive.CoefficientExpansion
