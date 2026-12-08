import Langlands.Global.Hecke.HeckeResidue
import Langlands.Global.Factors.HeckeLocalData
import Langlands.Global.Factors.HeckeArchimedeanZeta
import Langlands.Automorphic.AssociatedAdditiveInputs
import Mathlib.Analysis.Meromorphic.Order

/-!
# Local behaviour of a completed Hecke L-function away from the dual pole

Let `χ` be a Hecke character of a number field `K` and `Λ` a meromorphic function whose
product with the archimedean denominators is the finite Euler product of `χ` on a right
half-plane, for archimedean presentations `dR`, `dC` of `χ`. Write `e = scalingExponent dR dC`
and `n = [K : ℚ]`. This module shows that at every `s₀` with `e + n (s₀ - 1) ≠ 0` the function
`(s - s₀) Λ(s)` agrees on a punctured neighbourhood of `s₀` with a function `h` holomorphic at
`s₀`, and that `h(s₀) ≠ 0` exactly when `χ ‖·‖^{s₀}` is trivial (`exists_sub_mul_eventuallyEq`).

On a punctured neighbourhood of such a point `Λ` agrees with the quotient
`(∑_C classFactor_C · M_C) / (w E)` built in the
proof of the global functional equation. Here `M_C` are the class theta Mellin transforms, `w` is
the number of roots of unity in `K`, and `E` is the entire nowhere-vanishing function of
`exists_archimedeanZeta`, which on a right half-plane equals the Gaussian archimedean zeta
integral times the product of the denominators of the archimedean local factors (the reciprocal
archimedean L-factors). Each term `B_C Ĩ(s - 1)` agrees on that punctured neighbourhood with a
function holomorphic at `s₀`, and the remaining possible pole comes from the terms `-A_C Ĩ(s)`,
whose coefficient is analysed in `Langlands.Global.Hecke.HeckeResidue`. These are statements
about germs: at a zero of a dyadic denominator `1 - ratio⁻¹` the definition gives `Ĩ = 0`, which
in general is not the value of the holomorphic extension.

The module also records two facts about germs: `eventually_sub_mul_eq_of_ne_zero` and
`exists_eventually_eq_of_eq_zero` turn such an `h` into the two conclusions of
`HeckeCompletedLFunctionPolesStatement`, and `eventuallyEq_nhdsNE_of_eq_of_lt_re` is the identity
theorem for functions meromorphic on `ℂ` that agree on a right half-plane.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open Module
open scoped NumberField NNReal Classical nonZeroDivisors

namespace Langlands.Global.HeckePoles

open Langlands.LocalFactor.PadicAbelian Langlands.Global.CompletionPadic
open Langlands.ClassFieldTheory.Global Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeTheta Langlands.LocalFactor.Archimedean
open Langlands.Global.HeckeDivisorEulerProduct
open Langlands.Global.HeckeFunctionalEquation Langlands.HarmonicAnalysis
open Langlands.Global.HeckeAssembly

universe u

variable {K : Type u} [Field K] [NumberField K]

/-! ### Germs -/

/-- If `(s - s₀) Λ(s)` agrees off `s₀` near `s₀` with a function `h` holomorphic at `s₀` and
`h(s₀) ≠ 0`, then `(s - s₀) Λ(s) = h(s)` near `s₀` at every point where `Λ` is holomorphic. In
particular `Λ` is not holomorphic at `s₀`. -/
theorem eventually_sub_mul_eq_of_ne_zero {Λ h : ℂ → ℂ} {s₀ : ℂ} (hh : AnalyticAt ℂ h s₀)
    (heq : (fun s => (s - s₀) * Λ s) =ᶠ[𝓝[≠] s₀] h) (h0 : h s₀ ≠ 0) :
    ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ Λ s → (s - s₀) * Λ s = h s := by
  have hev : ∀ᶠ s in 𝓝 s₀, s ≠ s₀ → (s - s₀) * Λ s = h s := eventually_nhdsWithin_iff.mp heq
  filter_upwards [hev] with s hs hΛ
  by_cases hss : s = s₀
  · exfalso
    rw [hss] at hΛ
    have h1 : Tendsto (fun s => (s - s₀) * Λ s) (𝓝[≠] s₀) (𝓝 ((s₀ - s₀) * Λ s₀)) :=
      ((continuousAt_id.sub continuousAt_const).mul hΛ.continuousAt).continuousWithinAt.tendsto
    have h2 : Tendsto (fun s => (s - s₀) * Λ s) (𝓝[≠] s₀) (𝓝 (h s₀)) :=
      (hh.continuousAt.continuousWithinAt.tendsto).congr' heq.symm
    rw [sub_self, zero_mul] at h1
    exact h0 (tendsto_nhds_unique h2 h1)
  · exact hs hss

/-- If `(s - s₀) Λ(s)` agrees off `s₀` near `s₀` with a function `h` holomorphic at `s₀` and
`h(s₀) = 0`, then `Λ` agrees near `s₀`, at every point where it is holomorphic, with a function
holomorphic at `s₀`. -/
theorem exists_eventually_eq_of_eq_zero {Λ h : ℂ → ℂ} {s₀ : ℂ} (hh : AnalyticAt ℂ h s₀)
    (heq : (fun s => (s - s₀) * Λ s) =ᶠ[𝓝[≠] s₀] h) (h0 : h s₀ = 0) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c s₀ ∧ ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ Λ s → Λ s = c s := by
  have hc : AnalyticAt ℂ (dslope h s₀) s₀ := by
    obtain ⟨p, hp⟩ := hh
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hval : ∀ s, s ≠ s₀ → (s - s₀) * Λ s = h s → Λ s = dslope h s₀ s := fun s hne hs => by
    rw [dslope_of_ne _ hne, slope_def_field, h0, sub_zero, ← hs]
    field_simp [sub_ne_zero.mpr hne]
  refine ⟨dslope h s₀, hc, ?_⟩
  have hev : ∀ᶠ s in 𝓝 s₀, s ≠ s₀ → (s - s₀) * Λ s = h s := eventually_nhdsWithin_iff.mp heq
  filter_upwards [hev] with s hs hΛ
  by_cases hss : s = s₀
  · rw [hss] at hΛ ⊢
    have h1 : Tendsto Λ (𝓝[≠] s₀) (𝓝 (Λ s₀)) := hΛ.continuousAt.continuousWithinAt.tendsto
    have h2 : Tendsto (dslope h s₀) (𝓝[≠] s₀) (𝓝 (dslope h s₀ s₀)) :=
      hc.continuousAt.continuousWithinAt.tendsto
    have heq' : dslope h s₀ =ᶠ[𝓝[≠] s₀] Λ := by
      filter_upwards [heq, self_mem_nhdsWithin] with s hs hne
      exact (hval s hne hs).symm
    exact tendsto_nhds_unique h1 (h2.congr' heq')
  · exact hval s hss (hs hss)

/-- **Identity theorem on a half-plane.** Two functions meromorphic on `ℂ` that agree on a right
half-plane agree off `s₀` near every point `s₀`. -/
theorem eventuallyEq_nhdsNE_of_eq_of_lt_re {Λ₁ Λ₂ : ℂ → ℂ} (h₁ : MeromorphicOn Λ₁ Set.univ)
    (h₂ : MeromorphicOn Λ₂ Set.univ) {σ : ℝ} (heq : ∀ s : ℂ, σ < s.re → Λ₁ s = Λ₂ s)
    (s₀ : ℂ) : Λ₁ =ᶠ[𝓝[≠] s₀] Λ₂ := by
  have hF : MeromorphicOn (fun s => Λ₁ s - Λ₂ s) Set.univ := fun s hs =>
    (h₁ s hs).sub (h₂ s hs)
  set s₁ : ℂ := ((σ + 1 : ℝ) : ℂ) with hs₁_def
  have hs₁ : σ < s₁.re := by simp [s₁]
  have htop₁ : meromorphicOrderAt (fun s => Λ₁ s - Λ₂ s) s₁ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hW : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hs₁)] with s hs
    rw [heq s hs, sub_self]
  have htop := hF.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ s₁) (Set.mem_univ s₀) htop₁
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop] with s hs
  exact sub_eq_zero.mp hs

/-! ### Theta data with their constant term -/

section ThetaData

open scoped FourierTransform Real
open Langlands.Global.Hecke

variable (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)
  (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
  (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)

/-- The theta data of a divisor (`HeckeAssembly.exists_thetaData`), together with the value
`A = a_d(0) F(0)` of their constant term. -/
theorem exists_thetaData_constant (χ : HeckeCharacter K) (ψ : UnitaryAdditiveCharacter (Adeles K))
    (hdiag : ∀ x : K, ψ (diagonal K x) = 1)
    (ψf : ∀ v : FinitePlace K,
      @UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
        (topologicalData v).topology)
    (hf : ∀ v, IsFiniteAdditiveComponent ψ v (ψf v))
    (μ : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
    (hR : ∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v))
    (hC : ∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v))
    (d : FinitePlaceDivisor K) :
    ∃ T : (Hecke.fundamentalDyadicCone (K := K)).ThetaData volume,
      T.χ = mixedChar dR dC ∧
      T.l = Hecke.mixedCharTwo (fun v => (dR v).parity) (fun v => (dR v).exponent)
        (fun v => (dC v).weight) (fun v => (dC v).exponent) ∧
      (∀ x : mixedSpace K, T.f x = Hecke.thetaSeries (thetaCoeff χ d) (gaussF aR aC dR dC) x -
        thetaCoeff χ d 0 * gaussF aR aC dR dC 0) ∧
      (∀ x : mixedSpace K, T.g x =
        Hecke.thetaSeries (fourierThetaCoeff χ ψf μ d) (gaussG aR aC dR dC) x⁻¹ -
          fourierThetaCoeff χ ψf μ d 0 * gaussG aR aC dR dC 0) ∧
      T.A = thetaCoeff χ d 0 * gaussF aR aC dR dC 0 := by
  have haR : ∀ v, (aR v : ℝ) ≠ 0 := fun v => (aR v).ne_zero
  have haC : ∀ v, ((aC v : ℂˣ) : ℂ) ≠ 0 := fun v => (aC v).ne_zero
  have hprod := additiveProductFormula_of_global ψ hdiag ψf hf aR hR aC hC
  set n := additiveConductorDivisor ψ hdiag ψf hf aR hR aC hC with hn_def
  have hn : ∀ v, (topologicalData v).additiveConductor (ψf v) = n v := fun v => rfl
  have hψn : ∀ v ∉ n.support, (topologicalData v).additiveConductor (ψf v) = 0 := fun v hv =>
    by rw [hn v]; exact Finsupp.notMem_support_iff.mp hv
  obtain ⟨Sram, hSram⟩ := exists_finset_conductor_eq_zero χ
  set S := d.support ∪ Sram ∪ n.support with hS_def
  have hdS : d.support ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hramS : ∀ v ∉ S, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0 :=
    fun v hv => hSram v (fun h => hv (Finset.subset_union_right.trans Finset.subset_union_left h))
  have hnS : n.support ⊆ S := Finset.subset_union_right
  have hψS : ∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 :=
    fun v hv => hψn v (fun h => hv (hnS h))
  -- polynomial decay for Poisson summation
  set r : ℝ := (finrank ℝ (mixedSpace K) : ℝ) + 1
  have hr : (finrank ℝ (mixedSpace K) : ℝ) < r := lt_add_one _
  obtain ⟨CF, hCF⟩ := Hecke.exists_norm_mixedGaussian_le_rpow (fun v => (dR v).parity)
    (fun v => (dC v).weight) haR haC r
  obtain ⟨CG, hCG⟩ := Hecke.exists_norm_mixedGaussian_le_rpow (fun v => (dR v).parity)
    (-(fun v => (dC v).weight)) haR haC r
  set c := Hecke.mixedGaussianFTConst (fun v => (aR v : ℝ)) (fun v => ((aC v : ℂˣ) : ℂ))
    (fun v => (dR v).parity) (fun v => (dC v).weight)
  let F' : C(mixedSpace K, ℂ) := ⟨gaussF aR aC dR dC, continuous_gaussF aR aC dR dC⟩
  have hFF : ∀ w, ‖VectorFourier.fourierIntegral 𝐞 volume
      (Hecke.tracePairing (fun v => (aR v : ℝ)) (fun v => ((aC v : ℂˣ) : ℂ))) F' w‖ ≤
        (‖c‖ * CG) * (1 + ‖w‖) ^ (-r) := fun w => by
    change ‖VectorFourier.fourierIntegral 𝐞 volume _ (gaussF aR aC dR dC) w‖ ≤ _
    rw [gaussF, Hecke.fourierIntegral_mixedGaussian _ _ haR haC, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCG w) (norm_nonneg _)
  -- the Poisson relation
  have ha_eq : thetaCoeff χ d = Hecke.tensorCoeff S (fun v y => dilatedEulerTest χ d v y) :=
    funext (thetaCoeff_eq_tensorCoeff χ d S hdS hramS)
  have hb_eq : fourierThetaCoeff χ ψf μ d =
      Hecke.tensorCoeff S (fun v => Hecke.localFourier ψf μ v (dilatedEulerTest χ d v)) := by
    rw [← fourierDilatedEulerTest_eq]
    exact funext (fourierThetaCoeff_eq_tensorCoeff χ ψf μ d S hdS hramS hψS)
  have hpoisson : ∀ x ∈ fundamentalCone K,
      Hecke.thetaSeries (thetaCoeff χ d) (gaussF aR aC dR dC) x =
        (mixedEmbedding.norm x : ℂ)⁻¹ *
          Hecke.thetaSeries (fourierThetaCoeff χ ψf μ d) (gaussG aR aC dR dC) x⁻¹ := by
    intro x hx
    rw [ha_eq, hb_eq]
    exact Hecke.thetaSeries_tensorCoeff_eq haR haC hprod n hn μ S hnS (dilatedEulerTest χ d) F'
      hr hCF hFF (fundamentalCone.norm_pos_of_mem hx).ne'
  obtain ⟨e, -, he⟩ := exists_fourierThetaCoeff_support χ ψf μ n.support hψn d
  obtain ⟨CFg, cFg, hcFg, hFg⟩ := exists_gaussF_le aR aC dR dC
  refine ⟨Hecke.coneThetaData (Hecke.latticeIdeal d) (Hecke.latticeIdeal e)
    (mem_latticeIdeal_of_thetaCoeff_ne_zero χ d) he ⟨1, norm_thetaCoeff_le_one χ d⟩
    (exists_norm_fourierThetaCoeff_le χ ψf μ n.support hψn d)
    (continuous_gaussF aR aC dR dC) (continuous_gaussG aR aC dR dC) ⟨CFg, cFg, hcFg, hFg⟩
    (exists_gaussG_le aR aC dR dC)
    (Hecke.measurable_mixedCharFun _ _ _ _).aestronglyMeasurable
    (Hecke.exists_norm_mixedCharFun_le_cone _ _ _ _) hpoisson
    (Hecke.mixedCharTwo_ne_zero _ _ _ _) (fun x _ => Hecke.mixedCharFun_two_smul _ _ _ _ x),
    rfl, rfl, fun x => rfl, fun x => rfl, rfl⟩

end ThetaData

/-! ### The germ at a point other than the dual pole -/

section Germ

open Langlands.Global.Hecke

/-- The germ of `(s - s₀) Ĩ(s)` at `s₀` for theta data whose weight is homogeneous of exponent
`e`: on a punctured neighbourhood of `s₀` it agrees with a function `k` holomorphic at `s₀`,
with `k(s₀) = J(s₀) / (n log 2)` if `e + n s₀ = 0` and `k(s₀) = 0` otherwise (`n = dim E`). -/
theorem exists_sub_mul_Itilde {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {D : Hecke.DyadicCone E}
    {μ : Measure E} [μ.IsAddHaarMeasure] (T : D.ThetaData μ) (e : ℂ)
    (hχ : ∀ x ∈ D.C, ∀ r : ℝ, 0 < r → T.χ (r • x) = Complex.exp (Real.log r * e) * T.χ x)
    (hl : T.l = Complex.exp (Real.log 2 * e)) (s₀ : ℂ) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k s₀ ∧ (fun s => (s - s₀) * T.Itilde s) =ᶠ[𝓝[≠] s₀] k ∧
      k s₀ = if e + finrank ℝ E * s₀ = 0 then T.J s₀ / (Real.log 2 * finrank ℝ E) else 0 := by
  by_cases h0 : e + finrank ℝ E * s₀ = 0
  · obtain ⟨g, hg, hgv, hgeq⟩ := T.exists_analyticAt_sub_mul_eventuallyEq e hl h0
    exact ⟨g, hg, hgeq, by rw [ite_eq_left h0, hgv]⟩
  · obtain ⟨g, hg, hgeq⟩ := T.exists_analyticAt_eventuallyEq e hχ hl h0
    refine ⟨fun s => (s - s₀) * g s, (analyticAt_id.sub analyticAt_const).mul hg, ?_,
      by simp only [sub_self, zero_mul, ite_eq_right h0]⟩
    filter_upwards [hgeq] with s hs
    rw [hs]

/-- **The germ of `(s - s₀) Λ(s)` away from the dual pole.** Let `Λ` be meromorphic on `ℂ`, with
`∏_{v ∤ ∞} L_v(χ_v, s) = Λ(s) · ∏_{v | ∞} (denominator of L_v(χ_v, s))` on a right half-plane,
the product on the left being the Euler product over the finite places of `K` only, for
archimedean presentations `dR`, `dC` of `χ`, and let `e + n (s₀ - 1) ≠ 0`, where
`e = scalingExponent dR dC` and `n = [K : ℚ]`. Then `(s - s₀) Λ(s)` agrees on a punctured
neighbourhood of `s₀` with a function `h` holomorphic at `s₀`, and `h(s₀) ≠ 0` exactly when
`χ ‖·‖^{s₀}` is trivial. -/
theorem exists_sub_mul_eventuallyEq (χ : HeckeCharacter K) {Λ : ℂ → ℂ}
    (hmer : MeromorphicOn Λ Set.univ) {σ₀ : ℝ}
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (hR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (hC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v))
    (hprod : ∀ s : ℂ, σ₀ < s.re → HasProd (fun v : FinitePlace K =>
        lFactor (topologicalData v) (χ.finiteComponent v) s)
      (Λ s * ((∏ v, (dR v).lFactor.denominator s) * ∏ v, (dC v).lFactor.denominator s)))
    {s₀ : ℂ} (hB : scalingExponent dR dC + finrank ℝ (mixedSpace K) * (s₀ - 1) ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h s₀ ∧ (fun s => (s - s₀) * Λ s) =ᶠ[𝓝[≠] s₀] h ∧
      (h s₀ ≠ 0 ↔ ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s₀ = 1) := by
  -- the additive character and the local data
  set ψ := standardGlobalAdditiveCharacter K
  have hdiag : ∀ x : K, ψ (diagonal K x) = 1 := standardGlobalAdditiveCharacter_diagonal K
  obtain ⟨hloc, hreal, hcpx⟩ := localData χ ψ hdiag
  obtain ⟨-, hreal', hcpx'⟩ := localData χ⁻¹ ψ hdiag
  choose ψf hf hμ using hloc
  let μ : ∀ v, SelfDualHaar (topologicalData v) (ψf v) := fun v => (hμ v).some
  choose aR hRa using fun v : {v : InfinitePlace K // v.IsReal} => (hreal v.1 v.2).1
  choose aC hCa using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx v.1 v.2).1
  choose dR' hR' using fun v : {v : InfinitePlace K // v.IsReal} => (hreal' v.1 v.2).2
  choose dC' hC' using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx' v.1 v.2).2
  -- the archimedean and finite inputs
  obtain ⟨E, -, σA, hEd, -, hE0, -, hZ, -, -⟩ :=
    exists_archimedeanZeta χ aR aC dR dR' hR hR' dC dC' hC hC'
  obtain ⟨σf, S, -, -, hfin⟩ :=
    exists_finiteMellin_common_halfPlane χ ψ hdiag ψf hf μ aR hRa aC hCa
  choose T hTχ hTl hTf _hTg hTA using fun C : ClassGroup (𝓞 K) =>
    exists_thetaData_constant aR aC dR dC χ ψ hdiag ψf hf μ hRa hCa (classRepresentative C)
  obtain ⟨σM, hσM⟩ := (T 1).exists_re_gt
  have hratio_eq : ∀ C w, (T C).ratio w = (T 1).ratio w := fun C w => by
    rw [DyadicCone.ThetaData.ratio, DyadicCone.ThetaData.ratio, hTl, hTl]
  set w : ℂ := (Units.torsionOrder K : ℂ) with hw_def
  have hw : w ≠ 0 := Nat.cast_ne_zero.mpr (Units.torsionOrder_pos K).ne'
  set infDen : ℂ → ℂ := fun s =>
    (∏ v, (dR v).lFactor.denominator s) * ∏ v, (dC v).lFactor.denominator s with hinfDen
  -- the quotient of the class theta Mellin transforms by `w E`
  let Λ' : ℂ → ℂ := fun s =>
    (∑ C, classFactor χ (classRepresentative C) s * (T C).M s) / (w * E s)
  have hmer' : MeromorphicOn Λ' Set.univ := by
    intro z _
    have h1 : MeromorphicAt
        (fun s => ∑ C, classFactor χ (classRepresentative C) s * (T C).M s) z := by
      have := MeromorphicAt.sum (s := Finset.univ)
        (G := fun C s => classFactor χ (classRepresentative C) s * (T C).M s) (x := z)
        (fun C _ => ((differentiable_classFactor χ _).analyticAt z).meromorphicAt.mul
          ((T C).meromorphicOn_M z (Set.mem_univ z)))
      exact this.congr (Filter.Eventually.of_forall fun s => Finset.sum_apply _ _ _)
    exact h1.div ((analyticAt_const.mul (hEd.analyticAt z)).meromorphicAt)
  -- `Λ = Λ'` on a right half-plane
  set σI : ℝ := ∑ v, ‖(dR v).exponent‖ + ∑ v, ‖(dC v).exponent‖ with hσI_def
  have hagree : ∀ s : ℂ, max (max σA σf) (max (max σM σI) σ₀) < s.re → Λ s = Λ' s := by
    intro s hs
    have hsA : σA < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
    have hsf : σf < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
    have hsM : σM < s.re := lt_of_le_of_lt
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hs
    have hsI : σI < s.re := lt_of_le_of_lt
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hs
    have hs₀ : σ₀ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
    obtain ⟨hsumN, -, -, hprod1, -, -, -⟩ := hfin s hsf
    have hσR : ∀ v, ‖(dR v).exponent‖ ≤ σI := fun v => by
      have h1 := Finset.single_le_sum (f := fun v => ‖(dR v).exponent‖)
        (fun v _ => norm_nonneg _) (Finset.mem_univ v)
      have h2 := Finset.sum_nonneg (s := Finset.univ) (fun v _ => norm_nonneg (dC v).exponent)
      simp only [σI]
      linarith
    have hσC : ∀ v, ‖(dC v).exponent‖ ≤ σI := fun v => by
      have h1 := Finset.single_le_sum (f := fun v => ‖(dC v).exponent‖)
        (fun v _ => norm_nonneg _) (Finset.mem_univ v)
      have h2 := Finset.sum_nonneg (s := Finset.univ) (fun v _ => norm_nonneg (dR v).exponent)
      simp only [σI]
      linarith
    have hRint : ∀ v, 0 < (s + (dR v).exponent + (((dR v).parity : ℕ) : ℂ)).re := fun v => by
      have := Complex.abs_re_le_norm (dR v).exponent
      have := hσR v
      simp only [Complex.add_re, Complex.natCast_re]
      have := Nat.cast_nonneg (α := ℝ) ((dR v).parity : ℕ)
      linarith [abs_le.mp ‹|((dR v).exponent).re| ≤ _›]
    have hCint : ∀ v, 0 < (s + (dC v).exponent + (((dC v).weight.natAbs : ℂ)) / 2).re :=
      fun v => by
        have := Complex.abs_re_le_norm (dC v).exponent
        have := hσC v
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]
        have := Nat.cast_nonneg (α := ℝ) ((dC v).weight.natAbs)
        linarith [abs_le.mp ‹|((dC v).exponent).re| ≤ _›]
    have hint := integrable_mixedGaussian_mul_mixedCharFun (fun v => (aR v : ℝ))
      (fun v => ((aC v : ℂˣ) : ℂ)) (fun v => (dR v).parity) (fun v => (dR v).exponent)
      (fun v => (dC v).weight) (fun v => (dC v).exponent) (fun v => (aR v).ne_zero)
      (fun v => (aC v).ne_zero) s hRint hCint
    have hprimal := sum_classFactor_mul_M aR aC dR dC χ hR hC T hTχ hTf s
      (fun C => by rw [hratio_eq]; exact (hσM s hsM).1) hsumN hint
    set Zs := ∫ y, gaussF aR aC dR dC y * mixedChar dR dC y *
      (mixedEmbedding.norm y : ℂ) ^ (s - 1) with hZs_def
    have hZs : Zs * infDen s = E s := hZ s hsA
    have hZne : Zs * infDen s ≠ 0 := hZs ▸ hE0 s
    have h1 : Zs ≠ 0 := left_ne_zero_of_mul hZne
    have h2 : infDen s ≠ 0 := right_ne_zero_of_mul hZne
    have hval : Λ' s * infDen s = finiteMellin χ s := by
      simp only [Λ']
      rw [hprimal, ← hZs]
      field_simp
      rw [hw_def]
      ring
    rw [← hval] at hprod1
    exact mul_right_cancel₀ h2 ((hprod s hs₀).unique hprod1)
  have hΛ : Λ =ᶠ[𝓝[≠] s₀] Λ' := eventuallyEq_nhdsNE_of_eq_of_lt_re hmer hmer' hagree s₀
  -- the theta data are homogeneous of exponent `e`
  set e := scalingExponent dR dC with he_def
  set n : ℕ := finrank ℝ (mixedSpace K) with hn_def
  have hχT : ∀ C, ∀ x ∈ (Hecke.fundamentalDyadicCone (K := K)).C, ∀ r : ℝ, 0 < r →
      (T C).χ (r • x) = Complex.exp (Real.log r * e) * (T C).χ x := fun C x _ r hr => by
    rw [hTχ, mixedChar_smul dR dC hr]
  have hlT : ∀ C, (T C).l = Complex.exp (Real.log 2 * e) := fun C => by
    rw [hTl]
    have h := mixedChar_smul dR dC (two_pos : (0 : ℝ) < 2) (1 : mixedSpace K)
    rw [show mixedChar dR dC 1 = 1 from Hecke.mixedCharFun_one _ _ _ _, mul_one] at h
    exact h
  have hJ : ∀ C, (T C).J = (T 1).J := fun C => by
    funext z
    simp only [DyadicCone.ThetaData.J, hTχ]
  -- the germ of `(s - s₀) M_C(s)` for each class
  have hclass : ∀ C, ∃ k : ℂ → ℂ, AnalyticAt ℂ k s₀ ∧
      (fun s => (s - s₀) * (T C).M s) =ᶠ[𝓝[≠] s₀] k ∧
      k s₀ = -(T C).A *
        (if e + n * s₀ = 0 then (T 1).J s₀ / (Real.log 2 * n) else 0) := fun C => by
    obtain ⟨g, hg, hgeq⟩ := (T C).exists_analyticAt_eventuallyEq e (hχT C) (hlT C) hB
    obtain ⟨k, hk, hkeq, hkv⟩ := exists_sub_mul_Itilde (T C) e (hχT C) (hlT C) s₀
    have ht : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] s₀) (𝓝[≠] (s₀ - 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_sub_right (1 : ℂ)).tendsto s₀).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs h => hs (sub_left_inj.mp h)⟩
    have hgeq' := hgeq.comp_tendsto ht
    refine ⟨fun s => (s - s₀) * ((T C).E1 s + (T C).E2 s + (T C).B * g (s - 1)) - (T C).A * k s,
      ?_, ?_, ?_⟩
    · have hsub : AnalyticAt ℂ (fun s : ℂ => s - 1) s₀ := analyticAt_id.sub analyticAt_const
      have hg' : AnalyticAt ℂ (fun s => g (s - 1)) s₀ := hg.comp_of_eq hsub rfl
      exact ((analyticAt_id.sub analyticAt_const).mul ((((T C).E1_differentiable.analyticAt s₀).add
        ((T C).E2_differentiable.analyticAt s₀)).add (analyticAt_const.mul hg'))).sub
        (analyticAt_const.mul hk)
    · filter_upwards [hgeq', hkeq] with s hs1 hs2
      simp only [Function.comp_apply] at hs1 hs2
      simp only [DyadicCone.ThetaData.M]
      rw [← hs2, ← hs1]
      ring
    · simp only [sub_self, zero_mul, zero_sub, hkv, hJ C, neg_mul, hn_def]
  choose k hk hkeq hkv using hclass
  refine ⟨fun s => (∑ C, classFactor χ (classRepresentative C) s * k C s) / (w * E s), ?_, ?_, ?_⟩
  · have hsum : AnalyticAt ℂ
        (fun s => ∑ C, classFactor χ (classRepresentative C) s * k C s) s₀ := by
      have h := Finset.analyticAt_sum (𝕜 := ℂ) Finset.univ
        (f := fun C s => classFactor χ (classRepresentative C) s * k C s) (c := s₀)
        (fun C _ => ((differentiable_classFactor χ _).analyticAt s₀).mul (hk C))
      convert h using 1
      funext s
      simp only [Finset.sum_apply]
    exact hsum.div (analyticAt_const.mul (hEd.analyticAt s₀)) (mul_ne_zero hw (hE0 s₀))
  · have hall : ∀ᶠ s in 𝓝[≠] s₀, ∀ C, (s - s₀) * (T C).M s = k C s :=
      Filter.eventually_all.mpr fun C => hkeq C
    filter_upwards [hΛ, hall] with s hs1 hs2
    rw [hs1]
    simp only [Λ']
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← hs2 C]
    ring
  · have hlog : ((Real.log 2 : ℂ) * n) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne')
        (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
    have hval : (∑ C, classFactor χ (classRepresentative C) s₀ * k C s₀) / (w * E s₀) =
        -((∑ C, classFactor χ (classRepresentative C) s₀ *
          thetaCoeff χ (classRepresentative C) 0) * gaussF aR aC dR dC 0 *
            (if e + n * s₀ = 0 then (T 1).J s₀ / (Real.log 2 * n) else 0)) / (w * E s₀) := by
      simp only [hkv, hTA]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun C _ => ?_
      ring
    show (∑ C, classFactor χ (classRepresentative C) s₀ * k C s₀) / (w * E s₀) ≠ 0 ↔ _
    rw [hval]
    by_cases he : e + n * s₀ = 0
    · rw [ite_eq_left he]
      have hR' : -((∑ C, classFactor χ (classRepresentative C) s₀ *
          thetaCoeff χ (classRepresentative C) 0) * gaussF aR aC dR dC 0 *
            ((T 1).J s₀ / (Real.log 2 * n))) / (w * E s₀) =
          -(((∑ C, classFactor χ (classRepresentative C) s₀ *
            thetaCoeff χ (classRepresentative C) 0) * gaussF aR aC dR dC 0 * (T 1).J s₀) /
              ((Real.log 2 * n) * (w * E s₀))) := by
        ring
      rw [hR', neg_ne_zero, div_ne_zero_iff,
        and_iff_left (mul_ne_zero hlog (mul_ne_zero hw (hE0 s₀)))]
      exact residue_ne_zero_iff (χ := χ) (dR := dR) (dC := dC) (hR := hR) (hC := hC) (aR := aR)
        (aC := aC) (T 1) (hTχ 1) he
    · rw [ite_eq_right he, mul_zero, neg_zero, zero_div]
      simp only [ne_eq, not_true_eq_false, false_iff]
      exact fun hT => he (scalingExponent_add_eq_zero_of_trivial (χ := χ) (dR := dR) (dC := dC)
        (hR := hR) (hC := hC) hT)

end Germ

end Langlands.Global.HeckePoles

end
