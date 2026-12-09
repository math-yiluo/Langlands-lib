import Langlands.Analysis.CompactSubgroupAverageDuality
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Two-sided averaging over a compact subgroup

The average of a continuous function over its left and right compact translates
is continuous, preserves compact support, and is bi-invariant for compact Haar
measure. For a bi-invariant ambient measure the average can pass between the
two entries of an integral pairing. -/

noncomputable section

open Function MeasureTheory Set
open scoped CompactlySupported Pointwise

namespace Langlands.Analysis

variable {G : Type*} [Group G] {K : Subgroup G}

private theorem mem_compactDoubleTranslate (t : Set G) (x : G) (z : K × K)
    (h : (z.1 : G) * x * (z.2 : G) ∈ t) :
    x ∈ (K : Set G) * t * (K : Set G) := by
  have h₁ : (z.1 : G)⁻¹ ∈ (K : Set G) := K.inv_mem z.1.property
  have h₂ : (z.2 : G)⁻¹ ∈ (K : Set G) := K.inv_mem z.2.property
  have hn := mul_mem_mul (mul_mem_mul h₁ h) h₂
  simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right] using hn

variable [MeasurableSpace G] (ν : Measure K)

/-- Average over the left and right translates by elements of a subgroup. -/
def compactSubgroupDoubleAverage (f : G → ℝ) (x : G) : ℝ :=
  ∫ z : K × K, f ((z.1 : G) * x * (z.2 : G)) ∂ν.prod ν

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [BorelSpace G] [CompactSpace K] [IsFiniteMeasure ν]

theorem continuous_compactSubgroupDoubleAverage [LocallyCompactSpace G]
    {f : G → ℝ} (hf : Continuous f) :
    Continuous (compactSubgroupDoubleAverage ν f) := by
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have h : Continuous (uncurry fun (x : G) (z : K × K) =>
      f ((z.1 : G) * x * (z.2 : G))) := by
    change Continuous (fun p : G × (K × K) => f ((p.2.1 : G) * p.1 * (p.2.2 : G)))
    fun_prop
  change Continuous (fun x => ∫ z : K × K, f ((z.1 : G) * x * (z.2 : G)) ∂ν.prod ν)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := ν.prod ν) h isCompact_univ

omit [IsFiniteMeasure ν] [SecondCountableTopology G] [BorelSpace G] in
theorem hasCompactSupport_compactSubgroupDoubleAverage {f : G → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (compactSubgroupDoubleAverage ν f) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr ‹CompactSpace K›
  refine HasCompactSupport.of_support_subset_isCompact ((hK.mul hf).mul hK) ?_
  intro x hx
  by_contra h
  apply hx
  have hz (z : K × K) : f ((z.1 : G) * x * (z.2 : G)) = 0 := by
    by_contra hz
    exact h (mem_compactDoubleTranslate _ x z (subset_tsupport _ hz))
  simp [compactSubgroupDoubleAverage, hz]

omit [SecondCountableTopology G] [CompactSpace K] in
theorem compactSubgroupDoubleAverage_mul_left [ν.IsMulRightInvariant]
    (f : G → ℝ) (k : K) (x : G) :
    compactSubgroupDoubleAverage ν f ((k : G) * x) = compactSubgroupDoubleAverage ν f x := by
  let e := (MeasurableEquiv.mulRight k).prodCongr (MeasurableEquiv.refl K)
  have he : MeasurePreserving e (ν.prod ν) (ν.prod ν) :=
    (measurePreserving_mul_right ν k).prod (MeasurePreserving.id ν)
  have h := he.integral_comp' (fun z : K × K => f ((z.1 : G) * x * (z.2 : G)))
  change (∫ z : K × K, f (↑(z.1 * k) * x * (z.2 : G)) ∂ν.prod ν) = _ at h
  simpa only [compactSubgroupDoubleAverage, Subgroup.coe_mul, mul_assoc] using h

omit [SecondCountableTopology G] [CompactSpace K] in
theorem compactSubgroupDoubleAverage_mul_right [ν.IsMulLeftInvariant]
    (f : G → ℝ) (k : K) (x : G) :
    compactSubgroupDoubleAverage ν f (x * (k : G)) = compactSubgroupDoubleAverage ν f x := by
  let e := (MeasurableEquiv.refl K).prodCongr (MeasurableEquiv.mulLeft k)
  have he : MeasurePreserving e (ν.prod ν) (ν.prod ν) :=
    (MeasurePreserving.id ν).prod (measurePreserving_mul_left ν k)
  have h := he.integral_comp' (fun z : K × K => f ((z.1 : G) * x * (z.2 : G)))
  change (∫ z : K × K, f ((z.1 : G) * x * ↑(k * z.2)) ∂ν.prod ν) = _ at h
  simpa only [compactSubgroupDoubleAverage, Subgroup.coe_mul, mul_assoc] using h

/-- Two-sided averaging may be passed across the integral pairing when the
first test has compact support and the second is continuous. -/
theorem integral_compactSubgroupDoubleAverage_mul [ν.IsInvInvariant] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (η : C_c(G, ℝ)) {f : G → ℝ} (hf : Continuous f) :
    (∫ x, compactSubgroupDoubleAverage ν η x * f x ∂μ) =
      ∫ x, η x * compactSubgroupDoubleAverage ν f x ∂μ := by
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let L : G × (K × K) → ℝ := fun p => η ((p.2.1 : G) * p.1 * (p.2.2 : G)) * f p.1
  let R : G × (K × K) → ℝ := fun p => η p.1 * f ((p.2.1 : G)⁻¹ * p.1 * (p.2.2 : G)⁻¹)
  have hL : Continuous L := by
    dsimp only [L]
    fun_prop
  have hR : Continuous R := by
    dsimp only [R]
    fun_prop
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr ‹CompactSpace K›
  have hLc : HasCompactSupport L := by
    refine .of_support_subset_isCompact
      (((hK.mul η.hasCompactSupport).mul hK).prod isCompact_univ) ?_
    intro p hp
    refine ⟨mem_compactDoubleTranslate _ p.1 p.2 (subset_tsupport _ ?_), trivial⟩
    exact fun h => hp (show L p = 0 by simp [L, h])
  have hRc : HasCompactSupport R := by
    refine .of_support_subset_isCompact (η.hasCompactSupport.prod isCompact_univ) ?_
    intro p hp
    refine ⟨subset_tsupport _ ?_, trivial⟩
    exact fun h => hp (show R p = 0 by simp [R, h])
  have hLi := hL.integrable_of_hasCompactSupport (μ := μ.prod (ν.prod ν)) hLc
  have hRi := hR.integrable_of_hasCompactSupport (μ := μ.prod (ν.prod ν)) hRc
  have hinv : MeasurePreserving ((MeasurableEquiv.inv K).prodCongr (MeasurableEquiv.inv K))
      (ν.prod ν) (ν.prod ν) := (Measure.measurePreserving_inv ν).prod (Measure.measurePreserving_inv ν)
  calc
    _ = ∫ x, ∫ z, L (x, z) ∂ν.prod ν ∂μ := by
      simp only [compactSubgroupDoubleAverage, L, integral_mul_const]
    _ = ∫ z, ∫ x, L (x, z) ∂μ ∂ν.prod ν :=
      (integral_prod L hLi).symm.trans (integral_prod_symm L hLi)
    _ = ∫ z, ∫ x, R (x, z) ∂μ ∂ν.prod ν := by
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      have h (x : G) : L (x, z) = R ((z.1 : G) * x * (z.2 : G), z) := by
        simp [L, R, mul_assoc]
      calc
        _ = ∫ x, R ((z.1 : G) * x * (z.2 : G), z) ∂μ :=
          integral_congr_ae (ae_of_all _ h)
        _ = ∫ x, R (x * (z.2 : G), z) ∂μ :=
          integral_mul_left_eq_self (fun x => R (x * (z.2 : G), z)) _
        _ = _ := integral_mul_right_eq_self (fun x => R (x, z)) _
    _ = ∫ x, ∫ z, R (x, z) ∂ν.prod ν ∂μ :=
      (integral_prod_symm R hRi).symm.trans (integral_prod R hRi)
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [compactSubgroupDoubleAverage, ← integral_const_mul]
      exact hinv.integral_comp' (fun z : K × K =>
        η x * f ((z.1 : G) * x * (z.2 : G)))

end Langlands.Analysis
