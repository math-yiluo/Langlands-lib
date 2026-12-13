import Langlands.Representation.RealReductive.FaceRayPolynomialGrowth
import Langlands.Representation.RealReductive.TemperedCoefficientLeadingExponents
import Langlands.Representation.RealReductive.HilbertSplitGrowth
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

/-! # Decay of bifinite coefficients along a standard face -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology

namespace Langlands.RealReductive.BifiniteInduction
open CoefficientExpansion
open private exists_leadingExponent_re_ge from
  Langlands.Representation.RealReductive.TemperedCoefficientLeadingExponents

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

private theorem face_decay {f : G → ℂ}
    {E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)}
    (hE : E.IsFaceExpansion f) (hle : ∀ ν ∈ E.exponents, (ν P.regularElement).re ≤ 0)
    {η : P.ComplexDual} (hη : 0 < (η P.regularElement).re) (m : P.zeroLeviSubgroup) :
    Tendsto (fun t : ℝ => Complex.exp ((P.rho (t • P.regularElement) : ℂ) - η (t • P.regularElement)) *
      f ((P.splitPartExp (t • P.regularElement) : G) * (m : G))) atTop (𝓝 0) := by
  let H := P.regularElement
  let δ := (η H).re
  let N := E.degreeBound
  obtain ⟨C, _, hC⟩ := faceRayPolynomialGrowth E f hE H (fun _ hα => hα.2) hle (1, m, 1)
  let D := C * Real.exp δ
  have hExp : Tendsto (fun s : ℝ => s ^ N * Real.exp (-δ * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) δ hη
  have hlim : Tendsto (fun t : ℝ => D * ((1 + t) ^ N * Real.exp (-δ * (1 + t)))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_id
    simpa only [Function.comp_apply, mul_zero] using (hExp.comp hshift).const_mul D
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with t hbound ht
  simp only [normalizedFaceValue, Subgroup.coe_one, one_mul, mul_one, abs_of_nonneg ht,
    norm_mul, Complex.norm_exp, Complex.ofReal_re] at hbound
  rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, map_smul,
    map_smul, smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ = Real.exp (-δ * t) * (Real.exp (P.rho H * t) *
        ‖f ((P.splitPartExp (t • H) : G) * (m : G))‖) := by
      rw [← mul_assoc, ← Real.exp_add, show -δ * t + P.rho H * t =
        t * P.rho H - t * (η H).re by unfold δ; ring]
    _ ≤ Real.exp (-δ * t) * (C * (1 + t)^N) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = _ := by
      unfold D
      rw [show -δ * t = δ + -δ * (1 + t) by ring, Real.exp_add]
      ring

/-- On a standard face, an additional strictly decaying exponential forces
the normalized coefficient to tend to zero. -/
theorem ray_decay (hAsym : CoefficientAsymptoticsStatement.{u,v})
    (hR : R.IsInnerType) (hz : R.zeroGroup = ⊤)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hMin : P₀.IsMinimal) (hFace : P₀.StandardFace P)
    {f : G → ℂ} (hZ : IsEnvelopingCenterFiniteFunction R f) (hK : IsKBifiniteFunction R f)
    (hLp : ∀ p : ℝ, 2 < p → MemLp (fun g : R.zeroGroup => f (g : G)) (ENNReal.ofReal p) μ)
    {η : P.ComplexDual} (hη : 0 < (η P.regularElement).re) (m : P.zeroLeviSubgroup) :
    Tendsto (fun t : ℝ => Complex.exp ((P.rho (t • P.regularElement) : ℂ) - η (t • P.regularElement)) *
      f ((P.splitPartExp (t • P.regularElement) : G) * (m : G))) atTop (𝓝 0) := by
  let H := hFace.inclusion P.regularElement
  have hH : H ∈ P₀.closedPositiveChamber := hFace.regular_mem
  have hnoncentral : ∃ α ∈ P₀.positiveRoots, 0 < α H := by
    by_contra hn
    have hker : ∀ α ∈ P₀.positiveRoots, α H = 0 := fun α hα =>
      le_antisymm (le_of_not_gt fun h => hn ⟨α, hα, h⟩) (hH α hα)
    have he := R.eq_zero_of_mem_lieSplitComponent_of_exp_mem hR
      (SplitGrowth.mem_lieSplitComponent_of_rootKernel P₀ hker) (by rw [hz]; exact Subgroup.mem_top _)
    have h0 : P.regularElement = 0 := Subtype.ext (congrArg (fun x : R.lieAlgebra => x.val) he)
    simp [h0] at hη
  have hχ : ∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
      ∀ (a : R.splitComponent) (g : G), f ((a : G) * g) = (χ a : ℂ) * f g := by
    refine ⟨1, continuous_const, fun a => by simp, fun a g => ?_⟩
    obtain ⟨e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
    let a₀ : R.zeroGroup := ⟨(a : G), hz.symm ▸ Subgroup.mem_top (a : G)⟩
    have h : e (a₀, 1) = e (1, a) := by simp [he, a₀]
    have ha : (1 : R.splitComponent) = a := congrArg Prod.snd (e.injective h)
    simp [← ha]
  obtain ⟨E₀, _, hfinite, _, hintegrable, hfaces⟩ := hAsym 𝔸 G R hR P₀ hMin f hZ hK
  obtain ⟨E, hE, _, hreg⟩ := hfaces P hFace
  refine face_decay hE ?_ hη m
  intro ν hν
  rw [hreg.1] at hν
  obtain ⟨ν₀, hν₀, rfl⟩ := hν
  obtain ⟨ξ, hξ, hle⟩ := exists_leadingExponent_re_ge hfinite hν₀
  apply (hle H hH).trans
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hcont : ContinuousAt (fun p : ℝ => (1 - 2 / p) * P₀.rho H) 2 := by
    fun_prop
  have hlim : Tendsto (fun p : ℝ => (1 - 2 / p) * P₀.rho H) (𝓝[>] 2) (𝓝 0) := by
    convert hcont.continuousWithinAt.tendsto using 2
    norm_num
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin (a := (2 : ℝ)) (s := Set.Ioi 2)] with p hp
  exact ((hintegrable hχ p (by linarith [Set.mem_Ioi.mp hp]) μ inferInstance).1
    (hLp p hp) ξ hξ H hH hnoncentral).le

end Langlands.RealReductive.BifiniteInduction
