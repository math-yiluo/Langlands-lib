import Langlands.Covering.KazhdanPatterson.KPArchIwasawaBorel
import Langlands.Analysis.CompactlySupportedMulConvolution

/-! # Complex unipotent averages of group convolutions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Archimedean Langlands.GeneralLinear Langlands.Hecke
open Langlands.Global.RankinSelbergGlobal.ComplexLocalIwasawa
open Langlands.Global.RankinSelbergGlobal.ComplexLocalWhittakerGauge (logTorus)
open MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Operator NNReal

variable {k : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "N" => Langlands.GeneralLinear.upperUnipotent k ℂ
local notation "K" => unitaryCompact ℂ k
local notation "A" => Fin k → ℝ

private instance : SecondCountableTopology N :=
  (upperEntryCoordinates k («K» := ℂ)).secondCountableTopology

private instance : LocallyCompactSpace N :=
  (upperEntryCoordinates k («K» := ℂ)).isClosedEmbedding.locallyCompactSpace

private def anCoordinates (g : G) : (A) × N :=
  (torusUnipotentHomeomorph k).symm (borelProjection g)

private lemma continuous_anCoordinates : Continuous (anCoordinates (k := k)) :=
  (torusUnipotentHomeomorph k).symm.continuous.comp continuous_borelProjection

private lemma anCoordinates_apply (t : A) (u : N) :
    anCoordinates (logTorus t * (u : G)) = (t,u) := by
  change (torusUnipotentHomeomorph k).symm (borelProjection (torusUnipotent t u : G)) = _
  rw [borelProjection_coe]
  exact (torusUnipotentHomeomorph k).symm_apply_apply (t,u)

variable [MeasurableSpace (Langlands.GeneralLinear k ℂ)]
  [BorelSpace (Langlands.GeneralLinear k ℂ)]

/-- Integration along a left translate of the upper unipotent group. -/
def unipotentAverage (ν : Measure N) (F : G → ℂ) (t : A) : ℂ :=
  ∫ u : N, F (logTorus t * (u : G)) ∂ν

private def averageKernel (t : A) (F H : G → ℂ) (u : N) (p : (A) × N) : ℂ :=
  F (logTorus p.1 * p.2.val) * H ((logTorus p.1 * p.2.val)⁻¹ * (logTorus t * u.val))

private lemma integrable_averageKernel (ν : Measure N) [IsHaarMeasure ν] [SigmaFinite ν]
    (t : A) {F H : G → ℂ} (hf : Continuous F) (hfc : HasCompactSupport F)
    (hh : Continuous H) (hhc : HasCompactSupport H) :
    Integrable (Function.uncurry (averageKernel t F H)) (ν.prod (volume.prod ν)) := by
  let P := fun x : G × G => ((anCoordinates (x.1*x.2)).2, anCoordinates x.1)
  have hp : Continuous P := by
    unfold P
    exact (continuous_anCoordinates.comp (continuous_fst.mul continuous_snd)).snd.prodMk
      (continuous_anCoordinates.comp continuous_fst)
  have hc : Continuous (Function.uncurry (averageKernel t F H)) := by
    unfold Function.uncurry averageKernel
    have ht := continuous_logTorus (n := k)
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((hfc.isCompact.prod hhc.isCompact).image hp)
  rintro ⟨u,s,v⟩ h
  let y := logTorus s * v.val
  let z := y⁻¹ * (logTorus t * u.val)
  change F y * H z ≠ 0 at h
  refine ⟨(y,z), ⟨subset_tsupport F (left_ne_zero_of_mul h),
    subset_tsupport H (right_ne_zero_of_mul h)⟩, ?_⟩
  change ((anCoordinates (y * (y⁻¹ * (logTorus t * u.val)))).2, anCoordinates y) = _
  rw [mul_inv_cancel_left, anCoordinates_apply, show anCoordinates y = (s,v) from
    anCoordinates_apply s v]

private lemma averageKernel_integral (ν : Measure N) [IsHaarMeasure ν] (s t : A)
    (F H : G → ℂ) (v : N) :
    (∫ u, averageKernel t F H u (s,v) ∂ν) =
      F (logTorus s * v.val) * unipotentAverage ν H (t-s) := by
  let w := (conjTorus (-(t-s)) v)⁻¹
  have he (u : N) : (logTorus s * v.val)⁻¹ * (logTorus t * u.val) =
      logTorus (t-s) * (w*u).val := by
    rw [inv_mul_eq_iff_eq_mul]
    have h := torusUnipotent_mul s (t-s) v (w*u)
    rw [add_sub_cancel, show conjTorus (-(t-s)) v * (w*u) = u from mul_inv_cancel_left _ _] at h
    exact congrArg Subtype.val h.symm
  simp only [averageKernel, he, integral_const_mul]
  exact congrArg (F (logTorus s * v.val) * ·)
    (integral_mul_left_eq_self (μ := ν) (fun u : N => H (logTorus (t-s) * u.val)) w)

/-- In diagonal-first Iwasawa coordinates the unipotent average intertwines
convolution with additive convolution up to a fixed positive Haar factor. -/
theorem exists_unipotentAverage_convolution (μ : Measure G) [IsHaarMeasure μ]
    (ν : Measure N) [IsHaarMeasure ν] [SigmaFinite ν] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ F H : G → ℂ,
      Continuous F → HasCompactSupport F → Continuous H → HasCompactSupport H →
      (∀ g : G, ∀ u : K, F (g * u.val) = F g) →
      (∀ g : G, ∀ u : K, H (u.val * g) = H g) → ∀ t : A,
      unipotentAverage ν (convolutionIntegral μ F H) t = (c : ℂ) *
        ∫ s, unipotentAverage ν F s * unipotentAverage ν H (t-s) := by
  obtain ⟨c,hc,hi⟩ := exists_integral_torusUnipotent μ ν
  refine ⟨c,hc,?_⟩
  intro F H hf hfc hh hhc hfr hhl t
  have he (u : N) : convolutionIntegral μ F H (logTorus t * u.val) =
      (c : ℂ) * ∫ p, averageKernel t F H u p ∂volume.prod ν := by
    apply hi (fun g : G => F g * H (g⁻¹ * (logTorus t * u.val))) (by fun_prop)
    intro g v
    rw [hfr, mul_inv_rev, mul_assoc, show v.val⁻¹ = (v⁻¹).val from rfl, hhl]
  have hk := integrable_averageKernel ν t hf hfc hh hhc
  rw [unipotentAverage]
  simp_rw [he]
  rw [integral_const_mul, integral_integral_swap hk,
    integral_prod (fun p : (A) × N => ∫ u, averageKernel t F H u p ∂ν) hk.integral_prod_right]
  simp only [averageKernel_integral, integral_mul_const, unipotentAverage]

end Langlands.KazhdanPatterson.KPArchRadial
