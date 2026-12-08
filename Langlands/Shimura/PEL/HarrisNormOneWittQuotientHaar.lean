import Langlands.Analysis.Local.LeftQuotientProduct
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Shimura.PEL.HarrisNormOneWittCentralizer

/-! # Quotient integration for a regular non-elliptic Witt representative -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology Langlands.QuotientIntegration
open scoped Classical ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "P₀" => harrisNormOneParabolic D C
local notation "N₀" => harrisNormOneWittUnipotent D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "M" => harrisRealNormalizedLevi D C
local notation "K" => harrisNormOneCompact D C
local notation "AP" => Multiplicative ℝ
local notation "j" => harrisNormOneWittLeviInclusion D C
local notation "I" => harrisNormOneIwasawaMul D C

/-- Take the left coset of the Iwasawa product with split coordinate equal to one. -/
def harrisNormOneIwasawaQuotientMap (δ : G) (x : M × (N × K)) :
    orbitalQuotient D δ :=
  leftQuotientMap (sliceCentralizer D δ) (I (((1, x.1), x.2.1), x.2.2))

theorem continuous_harrisNormOneIwasawaQuotientMap (δ : G) :
    Continuous (harrisNormOneIwasawaQuotientMap D C δ) :=
  continuous_quotient_mk'.comp
    ((continuous_harrisNormOneIwasawaMul D C).comp
      (((continuous_const.prodMk continuous_fst).prodMk
        (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))

private theorem iwasawa_mul_eq (a : AP) (m : M) (x : N × K) :
    I (((a, m), x.1), x.2) = j (a, m) * I (((1, 1), x.1), x.2) := by
  apply Subtype.ext
  change ((harrisNormOneLeviUnipotentProduct D C ((a, m), x.1)).val : G) * x.2.val.val =
    (j (a, m)).val *
      (((harrisNormOneLeviUnipotentProduct D C ((1, 1), x.1)).val : G) * x.2.val.val)
  simp only [harrisNormOneLeviUnipotentProduct_val, harrisNormOneWittLeviInclusion_val,
    Subgroup.coe_mul, Subgroup.coe_one, map_one, one_mul, mul_assoc]

variable {γ : AlgebraInvolution.Points D.rationalInvolution ℝ}
  (R : HarrisWittLeviRepresentative D C γ)

local notation "δ" => (R.conjugator.val⁻¹ * γ * R.conjugator.val)
local notation "H" => sliceCentralizer D δ
local notation "HM" => harrisNormOneCompactLeviCentralizer D C δ
local notation "e" => harrisNormOneWittLeviCentralizerEquiv D C R
local notation "q" => leftQuotientMap H
local notation "ψ" => harrisNormOneIwasawaQuotientMap D C δ

private theorem iwasawa_mul_centralizer (a : AP) (h : HM) (m : M) (x : N × K) :
    I (((a, h.val * m), x.1), x.2) = (e (a, h)).val * I (((1, m), x.1), x.2) := by
  rw [harrisNormOneWittLeviCentralizerEquiv_val,
    iwasawa_mul_eq D C a (h.val * m) x, iwasawa_mul_eq D C 1 m x, ← mul_assoc, ← map_mul]
  simp

private local instance : MeasurableSpace AP := borel _
private local instance : BorelSpace AP := ⟨rfl⟩
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩

variable [Module.Finite ℚ A]

/-- Quotient Haar measure in compact Levi, unipotent, and right compact coordinates.
The compact centralizer factor is integrated with probability Haar measure. -/
theorem exists_pos_eq_smul_map_harrisNormOneIwasawaQuotientMap
    (μ : Measure G₁) [IsHaarMeasure μ]
    (μH : Measure H) [IsHaarMeasure μH] [IsMulRightInvariant μH]
    (ν : Measure (orbitalQuotient D δ)) (hν : IsCompatible H μ μH ν)
    (μA : Measure AP) [IsHaarMeasure μA] (μM : Measure M) [IsHaarMeasure μM]
    (μJ : Measure HM) [IsHaarMeasure μJ] [IsProbabilityMeasure μJ]
    (μN : Measure N) [IsHaarMeasure μN] (μK : Measure K) [IsHaarMeasure μK] :
    ∃ c : ℝ≥0, 0 < c ∧ ν = c • (μM.prod (μN.prod μK)).map ψ := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hH := isClosed_sliceCentralizer D δ
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G₁))
  let hι := isClosedEmbedding_harrisNormOneParabolicInclusion D C
  let : T2Space P₀ := hι.isEmbedding.t2Space
  let : LocallyCompactSpace P₀ := hι.locallyCompactSpace
  let : SecondCountableTopology P₀ := hι.isEmbedding.secondCountableTopology
  have hN₀ : IsClosed (N₀ : Set P₀) := by
    change IsClosed {p : P₀ | harrisRealParabolicProjection D C p.val = 1}
    exact isClosed_eq ((continuous_harrisRealParabolicProjection D C).comp continuous_subtype_val)
      continuous_const
  let : LocallyCompactSpace N₀ := hN₀.locallyCompactSpace
  let : SecondCountableTopology N₀ := inferInstanceAs (SecondCountableTopology (N₀ : Set P₀))
  let eN := harrisNormOneWittUnipotentEquiv D C
  let : SecondCountableTopology N := eN.symm.toHomeomorph.isEmbedding.secondCountableTopology
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_harrisNormOneCompact D C)
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G₁))
  let hM := (isEmbedding_harrisNormOneWittLeviInclusion D C).comp
    (isEmbedding_prodMkRight (Y := M) (1 : AP))
  let : SecondCountableTopology M := hM.secondCountableTopology
  let : T2Space M := hM.t2Space
  let : LocallyCompactSpace N := eN.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let eH := e
  let μH' := (μA.prod μJ).map eH
  let : IsHaarMeasure μH' := eH.isHaarMeasure_map _
  let d := haarScalarFactor μH' μH
  have hd : 0 < d := haarScalarFactor_pos_of_isHaarMeasure _ _
  have hdH : μH' = d • μH := isMulLeftInvariant_eq_smul _ _
  obtain ⟨c, hc, hμ⟩ := exists_pos_eq_smul_map_harrisNormOneIwasawaMul D C μ μA μM μN μK
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction H hH μH
  let ρ' : G₁ → ℝ≥0∞ := fun g => ρ g
  have hnorm (g : G₁) :
      (∫⁻ p, ρ' ((e p).val * g) ∂μA.prod μJ) = (d : ℝ≥0∞) := by
    have hg : Measurable (fun h : H => ρ' (h.val * g)) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const g).measurable
    have he : Measurable (e : AP × HM → H) := eH.continuous.measurable
    rw [← lintegral_map hg he]
    change (∫⁻ h : H, ρ' (h.val * g) ∂μH') = _
    rw [hdH, lintegral_smul_measure, hρ.lintegral_eq_one]
    simp [ENNReal.smul_def]
  have hI : Measurable I := (continuous_harrisNormOneIwasawaMul D C).measurable
  have hψ : Measurable ψ := (continuous_harrisNormOneIwasawaQuotientMap D C δ).measurable
  have hq : Measurable q := (leftQuotient_isOpenQuotientMap H).continuous.measurable
  refine ⟨c * d, mul_pos hc hd, ?_⟩
  have htest (f : orbitalQuotient D δ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ z, f z ∂ν) = (∫⁻ z, f z ∂((c * d) • (μM.prod (μN.prod μK)).map ψ)) := by
    let b : G₁ → ℝ≥0∞ := fun g => f (q g) * ρ' g
    have hb : Measurable b := (hf.comp hq).mul hρ.measurable
    have hfiber (x : N × K) :
        (∫⁻ p : AP × M, b (I ((p, x.1), x.2)) ∂μA.prod μM) =
          (d : ℝ≥0∞) * ∫⁻ m, f (ψ (m, x)) ∂μM := by
      let u : (AP × HM) × M → ℝ≥0∞ := fun p => b (I (((p.1.1, p.1.2.val * p.2), x.1), x.2))
      have hu : Measurable u := hb.comp (hI.comp (by fun_prop))
      have hInner (a : AP) (h : HM) :
          (∫⁻ m, u ((a, h), m) ∂μM) = ∫⁻ m, b (I (((a, m), x.1), x.2)) ∂μM :=
        lintegral_mul_left_eq_self (μ := μM) (fun m => b (I (((a, m), x.1), x.2))) h.val
      have hquot (h : H) (g : G₁) : q (h.val * g) = q g :=
        (leftQuotient_mk_eq_mk_iff H _ _).mpr (by simp [h.property])
      calc
        (∫⁻ p : AP × M, b (I ((p, x.1), x.2)) ∂μA.prod μM)
            = ∫⁻ a, ∫⁻ m, b (I (((a, m), x.1), x.2)) ∂μM ∂μA :=
          lintegral_prod _ (hb.comp (hI.comp (by fun_prop))).aemeasurable
        _ = ∫⁻ a, ∫⁻ h, ∫⁻ m, u ((a, h), m) ∂μM ∂μJ ∂μA := by simp_rw [hInner, lintegral_const]; simp
        _ = ∫⁻ p : AP × HM, ∫⁻ m, u (p, m) ∂μM ∂μA.prod μJ :=
          lintegral_lintegral hu.lintegral_prod_right'.aemeasurable
        _ = ∫⁻ m, ∫⁻ p : AP × HM, u (p, m) ∂μA.prod μJ ∂μM :=
          lintegral_lintegral_swap hu.aemeasurable
        _ = ∫⁻ m, f (ψ (m, x)) * (d : ℝ≥0∞) ∂μM := by
          refine lintegral_congr fun m => ?_
          let g := I (((1, m), x.1), x.2)
          have hm : Measurable (fun p : AP × HM => ρ' ((e p).val * g)) :=
            hρ.measurable.comp ((continuous_subtype_val.comp eH.continuous).mul_const g).measurable
          simp only [u, iwasawa_mul_centralizer D C R, b, hquot]
          rw [lintegral_const_mul _ hm, hnorm g]
          rfl
        _ = _ := by
          simp_rw [mul_comm _ (d : ℝ≥0∞)]
          exact lintegral_const_mul _ (hf.comp (hψ.comp (by fun_prop)))
    let μX := μN.prod μK
    let t : (AP × M) × (N × K) → G₁ := fun p => I ((p.1, p.2.1), p.2.2)
    have ht : Measurable t := hI.comp (by fun_prop)
    have hprod :
        (∫⁻ p, b (I p) ∂((μA.prod μM).prod μN).prod μK) =
          ∫⁻ p, b (t p) ∂(μA.prod μM).prod μX :=
      (measurePreserving_prodAssoc (μA.prod μM) μN μK).lintegral_comp (hb.comp ht)
    rw [hν.lintegral_eq_lintegral_mul_comp hH hρ hf]
    change (∫⁻ g, b g ∂μ) = _
    rw [hμ, lintegral_smul_measure, lintegral_map hb hI, hprod,
      lintegral_prod_symm (fun p => b (t p)) (hb.comp ht).aemeasurable]
    simp_rw [t, hfiber]
    have hmx : Measurable (fun x : N × K => ∫⁻ m : M, f (ψ (m, x)) ∂μM) :=
      (hf.comp hψ).lintegral_prod_left'
    rw [lintegral_const_mul _ hmx,
      ← lintegral_prod_symm' (fun p => f (ψ p)) (hf.comp hψ), ← lintegral_map hf hψ,
      lintegral_smul_measure]
    simp only [ENNReal.smul_def, ENNReal.coe_mul, smul_eq_mul, mul_assoc]
    rfl
  ext s hs
  simpa only [lintegral_indicator_one hs] using htest (s.indicator 1)
    (measurable_one.indicator hs)

end Langlands.Shimura.KottwitzReal
