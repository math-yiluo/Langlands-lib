import Langlands.Automorphic.DivisionZetaFiniteTailNorm
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.Factors.ZetaTailNonzero
import Langlands.TraceFormula.RestrictedTensor.ProductIntegration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # A nonzero analytic value of the global direct zeta continuation -/

noncomputable section

open CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.FunctionalEquationComparison

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "Ad" => AdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G

private local instance : MeasurableSpace G∞ := borel _
private local instance : BorelSpace G∞ := ⟨rfl⟩
private local instance : MeasurableSpace Gf := borel _
private local instance : BorelSpace Gf := ⟨rfl⟩

private theorem integrable_right_of_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {infiniteMeasure : Measure X} {ν : Measure Y} [SFinite infiniteMeasure] [SFinite ν]
    (a : X → ℂ) (b : Y → ℂ)
    (ha : ¬ a =ᵐ[infiniteMeasure] 0) (h : Integrable (fun q : X × Y => a q.1 * b q.2) (infiniteMeasure.prod ν)) :
    Integrable b ν := by
  by_contra hb
  apply ha
  filter_upwards [h.prod_right_ae] with x hx
  change a x = 0
  by_contra hax
  exact hb ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hax) b).mp hx)

set_option maxHeartbeats 2600000 in
/-- A direct zeta integral with a positive archimedean real part and a normalized compact
open finite norm-one locus has a nonzero analytic value on its right half-plane. -/
theorem divisionZetaGlobalNonzero (Φ : AdelicAlgebra F A → ℂ) (f : Ad → ℂ) (Z : ℂ → ℂ)
    (hZ : IsZetaContinuation F A Φ f Z)
    (a : G∞ → ℂ) (b : Gf → ℂ) (ha : Continuous a) (ha₀ : ∀ x, 0 ≤ (a x).re) (ha₁ : 0 < (a 1).re)
    (hb : Measurable b)
    (hproduct : ∀ x y, Φ (adelicUnitEquiv F A (pair F G x y)).val * f (pair F G x y) = a x * b y)
    (hbound : ∀ y, b y ≠ 0 → reducedNormAbs F A (ofFinite F G y) ≤ 1)
    (K : Set Gf) (hKo : IsOpen K) (hKc : IsCompact K) (hK₁ : (1 : Gf) ∈ K)
    (hunit : {y | reducedNormAbs F A (ofFinite F G y) = 1}.indicator b = K.indicator (fun _ => 1)) :
    ∃ z, AnalyticAt ℂ Z z ∧ Z z ≠ 0 := by
  let e := (split F G).symm
  let infiniteMeasure : Measure G∞ := Measure.haar
  obtain ⟨finiteMeasure, hη, hmap⟩ := TraceFormula.RestrictedTensor.exists_productHaar e infiniteMeasure (Measure.haar : Measure Ad)
  let : finiteMeasure.IsHaarMeasure := hη
  have hp : MeasurePreserving e (infiniteMeasure.prod finiteMeasure) (Measure.haar : Measure Ad) :=
    ⟨e.continuous.measurable, hmap⟩
  let wInf (x : G∞) := reducedNormAbs F A (ofInfinite F G x)
  let wf (y : Gf) := reducedNormAbs F A (ofFinite F G y)
  let aW (s : ℂ) (x : G∞) := a x * (wInf x : ℂ) ^ s
  let bW (s : ℂ) (y : Gf) := b y * (wf y : ℂ) ^ s
  have hfac (s : ℂ) : zetaIntegrand F A Φ f s ∘ e =
      fun z => aW s z.1 * bW s z.2 := by
    funext z
    change Φ (adelicUnitEquiv F A (pair F G z.1 z.2)).val * f (pair F G z.1 z.2) *
      (reducedNormAbs F A (pair F G z.1 z.2) : ℂ) ^ s = _
    have hpw : (reducedNormAbs F A (pair F G z.1 z.2) : ℂ) ^ s =
        (wInf z.1 : ℂ) ^ s * (wf z.2 : ℂ) ^ s := by
      change reducedNormPowerHom F A s (pair F G z.1 z.2) =
        reducedNormPowerHom F A s (ofInfinite F G z.1) * reducedNormPowerHom F A s (ofFinite F G z.2)
      rw [show pair F G z.1 z.2 = ofInfinite F G z.1 * ofFinite F G z.2 by
        simp only [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul], map_mul]
    rw [hproduct, hpw]
    change (a z.1 * b z.2) * ((wInf z.1 : ℂ) ^ s * (wf z.2 : ℂ) ^ s) =
      (a z.1 * (wInf z.1 : ℂ) ^ s) * (b z.2 * (wf z.2 : ℂ) ^ s)
    ring
  have hi (s : ℂ) (hs : (reducedDegree F A : ℝ) < s.re) :
      Integrable (fun z : G∞ × Gf => aW s z.1 * bW s z.2) (infiniteMeasure.prod finiteMeasure) :=
    hfac s ▸ hp.integrable_comp_of_integrable (hZ.2.2 s hs).1
  have hwa : Continuous wInf := (continuous_reducedNormAbs_of_simple F A).comp (ofInfinite F G).continuous
  have hwf : Continuous wf := (continuous_reducedNormAbs_of_simple F A).comp (ofFinite F G).continuous
  have hwa₀ (x : G∞) : 0 < wInf x := reducedNormAbs_pos F A _
  have hA (t : ℝ) (x : G∞) : aW (t : ℂ) x = a x * ((wInf x ^ t : ℝ) : ℂ) := by
    change a x * (wInf x : ℂ) ^ (t : ℂ) = a x * ((wInf x ^ t : ℝ) : ℂ)
    rw [Complex.ofReal_cpow (hwa₀ x).le]
  have haW (t : ℝ) : Continuous (aW (t : ℂ)) := by
    rw [funext (hA t)]
    exact ha.mul (Complex.continuous_ofReal.comp
      (hwa.rpow_const (fun x => Or.inl (hwa₀ x).ne')))
  have hw₁ : wInf 1 = 1 := by
    change reducedNormAbs F A (ofInfinite F G 1) = 1
    rw [map_one, reducedNormAbs_eq_characterNorm, map_one, Units.val_one, NNReal.coe_one]
  have haW₁ (t : ℝ) : aW (t : ℂ) 1 = a 1 := by
    simp only [aW, hw₁, Complex.ofReal_one, Complex.one_cpow, mul_one]
  let s₀ : ℝ := (reducedDegree F A : ℝ) + 1
  have hs₀ : (reducedDegree F A : ℝ) < (s₀ : ℂ).re := by simp [s₀]
  have han (t : ℝ) : ¬ aW (t : ℂ) =ᵐ[infiniteMeasure] 0 := by
    intro h
    have he := congrFun (Measure.eq_of_ae_eq h (haW t) continuous_const) 1
    rw [haW₁] at he
    exact ha₁.ne' (by simp [he])
  have hi₀ : Integrable (bW (s₀ : ℂ)) finiteMeasure :=
    integrable_right_of_product _ _ (han s₀) (hi _ hs₀)
  have hf := eventually_zetaWeight_integral_ne_zero finiteMeasure b wf hb.aestronglyMeasurable hwf.measurable
    (fun y => reducedNormAbs_pos F A (ofFinite F G y)) hbound hi₀
    K hKo.measurableSet (hKo.measure_pos finiteMeasure ⟨1, hK₁⟩) hKc.measure_ne_top hunit
  obtain ⟨t, ht⟩ := eventually_atTop.mp (hf.and (eventually_gt_atTop (reducedDegree F A : ℝ)))
  obtain ⟨htf, htn⟩ := ht t le_rfl
  have htr : (reducedDegree F A : ℝ) < (t : ℂ).re := by simpa only [Complex.ofReal_re] using htn
  have hif : ¬ bW (t : ℂ) =ᵐ[finiteMeasure] 0 := fun h =>
    htf (by rw [show (∫ y, bW (t : ℂ) y ∂finiteMeasure) = ∫ _ : Gf, (0 : ℂ) ∂finiteMeasure from integral_congr_ae h]; simp)
  have hia : Integrable (aW (t : ℂ)) infiniteMeasure := by
    have hs := (hi (t : ℂ) htr).swap
    change Integrable (fun q : Gf × G∞ => aW (t : ℂ) q.2 * bW (t : ℂ) q.1)
      (finiteMeasure.prod infiniteMeasure) at hs
    exact integrable_right_of_product _ _ hif ((funext fun q : Gf × G∞ => mul_comm
      (aW (t : ℂ) q.2) (bW (t : ℂ) q.1)) ▸ hs)
  have hap (x : G∞) : 0 ≤ (aW (t : ℂ) x).re := by
    rw [hA, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg (ha₀ x) (Real.rpow_nonneg (hwa₀ x).le t)
  have hpos : 0 < ∫ x, (aW (t : ℂ) x).re ∂infiniteMeasure :=
    integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp (haW t))
      (Complex.reCLM.integrable_comp hia) hap (by rw [haW₁]; exact ha₁.ne')
  have haInt : (∫ x, aW (t : ℂ) x ∂infiniteMeasure) ≠ 0 := by
    intro h0
    have h := integral_re hia
    rw [h0] at h
    exact hpos.ne' (by simpa using h)
  refine ⟨(t : ℂ), hZ.2.1 _ htr, ?_⟩
  have hchange :=
    hp.integral_comp e.toHomeomorph.measurableEmbedding (zetaIntegrand F A Φ f (t : ℂ))
  change (∫ q, (zetaIntegrand F A Φ f (t : ℂ) ∘ e) q ∂infiniteMeasure.prod finiteMeasure) =
    zetaIntegral F A Φ f (t : ℂ) at hchange
  rw [(hZ.2.2 _ htr).2, ← hchange, hfac, integral_prod_mul (aW (t : ℂ)) (bW (t : ℂ))]
  exact mul_ne_zero haInt htf

end Langlands.Automorphic.DivisionZeta
