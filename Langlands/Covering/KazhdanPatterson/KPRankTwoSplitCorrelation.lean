import Langlands.TraceFormula.TwistedKernelOperator
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped CompactlySupported ComplexConjugate Pointwise
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.TraceFormula

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsLocallyFiniteMeasure μ]

/-- Correlation with translation on the first argument. -/
def splitGroupCorrelation (f g : C_c(H, ℂ)) : C_c(H, ℂ) where
  toFun a := ∫ z, f (a*z) * conj (g z) ∂μ
  continuous_toFun := by
    have hc : Continuous (Function.uncurry fun a z : H => f (a*z) * conj (g z)) :=
      (f.continuous.comp continuous_mul).mul (Complex.continuous_conj.comp (g.continuous.comp continuous_snd))
    refine (continuous_parametric_integral_of_continuous (μ := μ) hc g.hasCompactSupport).congr fun a => ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    simp [image_eq_zero_of_notMem_tsupport hz]
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.isCompact.mul
      (g.hasCompactSupport.isCompact.inv)) fun a ha => ?_
    by_contra hn
    apply ha
    have he (z : H) : f (a*z) * conj (g z) = 0 := by
      by_contra h
      obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp h
      have hg' : g z ≠ 0 := fun hz => hg (by simp [hz])
      exact hn ⟨a*z,subset_tsupport _ hf,z⁻¹,inv_mem_inv.mpr (subset_tsupport _ hg'),mul_inv_cancel_right _ _⟩
    simp only [he,integral_zero]

theorem splitGroupCorrelation_apply (f g : C_c(H, ℂ)) (a : H) :
    splitGroupCorrelation μ f g a = ∫ z, f (a*z) * conj (g z) ∂μ := rfl

variable (Γ : Subgroup H) [DiscreteTopology Γ]
local notation "e" => ContinuousMulEquiv.refl H
local notation "p" => leftQuotientMap Γ

/-- Only finitely many group translates contribute over the support of the second test. -/
theorem tsum_splitGroupCorrelation (f g : C_c(H, ℂ)) :
    (∑' a : Γ, splitGroupCorrelation μ f g a.val) =
      ∫ z, (∑' a : Γ, f (a.val*z)) * conj (g z) ∂μ := by
  classical
  let V := {a : Γ | ∃ z ∈ tsupport g, f (a.val*z) ≠ 0}
  have hv : V.Finite := by
    have h := finite_twistedKernel_support Γ (e) continuous_id f
      (isCompact_singleton (x := (1 : H))) g.hasCompactSupport
    simpa [V] using h
  let B := fun (a : Γ) z => f (a.val*z) * conj (g z)
  have h0 (a : Γ) (ha : a ∉ hv.toFinset) (z : H) : B a z = 0 := by
    by_cases hz : z ∈ tsupport g
    · have hf : f (a.val*z) = 0 := by
        by_contra h
        exact ha (hv.mem_toFinset.mpr ⟨z,hz,h⟩)
      simp [B,hf]
    · simp [B,image_eq_zero_of_notMem_tsupport hz]
  have hi (a : Γ) : Integrable (B a) μ := by
    have hc : Continuous (B a) :=
      (f.continuous.comp (continuous_const.mul continuous_id)).mul (Complex.continuous_conj.comp g.continuous)
    exact hc.integrable_of_hasCompactSupport ((star g).hasCompactSupport.mul_left
      (f := fun z => f (a.val*z)))
  change (∑' a : Γ, ∫ z, B a z ∂μ) = _
  rw [tsum_eq_sum (s := hv.toFinset) (fun a ha => show (∫ z, B a z ∂μ) = 0 by
    simp only [h0 a ha,integral_zero])]
  change (∑ a ∈ hv.toFinset, ∫ z, B a z ∂μ) = _
  rw [← integral_finsetSum _ (fun a _ => hi a)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← tsum_mul_right]
  exact (tsum_eq_sum (f := fun a => B a z) (s := hv.toFinset) (fun a ha => h0 a ha z)).symm

variable [MeasurableSpace (LeftQuotient Γ)]

/-- Unfold the period of a correlation as a quotient pairing of the two periods. -/
theorem period_splitGroupCorrelation {ν : Measure (LeftQuotient Γ)}
    (hν : IsCompatible Γ μ Measure.count ν) (f g : C_c(H, ℂ))
    (F G : C_c(LeftQuotient Γ, ℂ))
    (hf : ∀ z, F (p z) = ∑' a : Γ, f (a.val*z))
    (hg : ∀ z, G (p z) = ∑' a : Γ, g (a.val*z)) :
    (∑' a : Γ, splitGroupCorrelation μ f g a.val) = ∫ z, F z * conj (G z) ∂ν := by
  have hG (z : LeftQuotient Γ) : quotientAverage Γ Measure.count ⇑(star g) z = conj (G z) := by
    induction z using Quotient.inductionOn with
    | h z =>
      have he := quotientAverage_count_star_eq Γ (e) continuous_id g 1 z
      simp only [twistedKernel,inv_one,one_mul] at he
      change quotientAverage Γ Measure.count ⇑(star g) (p z) = conj (G (p z))
      rw [hg]
      exact he
  have hc : Continuous (fun z => F (p z) * (star g) z) :=
    (F.continuous.comp (leftQuotient_isOpenQuotientMap Γ).continuous).mul (star g).continuous
  have he := hν.integral_formula _ hc ((star g).hasCompactSupport.mul_left (f := fun z => F (p z)))
  simp only [quotientAverage_pullback_mul,hG] at he
  rw [tsum_splitGroupCorrelation,he]
  simp only [hf]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
