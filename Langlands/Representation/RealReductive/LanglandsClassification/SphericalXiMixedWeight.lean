import Langlands.Representation.RealReductive.SphericalXiReflection

/-! # The mixed compact integral for Harish-Chandra's spherical function -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open MeasureTheory MeasureTheory.Measure Langlands.LinearLieGroup Langlands.HarmonicAnalysis
open scoped ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K

/-- The compact integral of two translated Iwasawa weights is their spherical coefficient. -/
theorem sphericalXi_mul_inv_eq_integral_iwasawaWeights (x y : G) :
    sphericalXi d (x * y⁻¹) =
      ∫ k : K, d.iwasawaWeight ((k : G) * x⁻¹) * d.iwasawaWeight ((k : G) * y⁻¹) ∂dk := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let := d.isClosed_iwasawaANSubgroup.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  have : μ.IsMulRightInvariant := R.isMulRightInvariant_haar μ
  let f (z : G) := d.iwasawaWeight (z * x⁻¹) * d.iwasawaWeight (z * y⁻¹)
  have hf : Continuous f :=
    (d.continuous_iwasawaWeight.comp (continuous_id.mul_const _)).mul
      (d.continuous_iwasawaWeight.comp (continuous_id.mul_const _))
  have hnonneg z : 0 ≤ f z := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hcov (p : d.iwasawaANSubgroup) (z : G) :
      ENNReal.ofReal (f ((p : G) * z)) = (modularCharacter p : ℝ≥0∞) * ENNReal.ofReal (f z) := by
    simp only [f, mul_assoc (p : G), d.iwasawaWeight_iwasawaANSubgroup_mul]
    rw [show (d.iwasawaWeight ↑p * d.iwasawaWeight (z * x⁻¹)) *
          (d.iwasawaWeight ↑p * d.iwasawaWeight (z * y⁻¹)) =
        d.iwasawaWeight ↑p ^ 2 * (d.iwasawaWeight (z * x⁻¹) * d.iwasawaWeight (z * y⁻¹)) by ring,
      ← d.modularCharacter_iwasawaANSubgroup p, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  let inherited : MeasurableSpace K := Subtype.instMeasurableSpace
  have hInherited : @BorelSpace K _ inherited :=
    Subtype.borelSpace (fun z : G => z ∈ K)
  have hTranslate (s : MeasurableSpace K) (hs : @BorelSpace K _ s) :
      letI := s
      ∀ ν : Measure K, ν.IsHaarMeasure →
        (∫⁻ k : K, ENNReal.ofReal (f ((k : G) * x)) ∂ν) =
          ∫⁻ k : K, ENNReal.ofReal (f (k : G)) ∂ν := by
    have heq : s = inherited := hs.measurable_eq.trans hInherited.measurable_eq.symm
    subst s
    intro ν hν
    exact CompactFactorization.lintegral_compact_mul_right_of_modular
      d.iwasawaANCompactHomeomorph d.iwasawaANCompactHomeomorph_apply
      d.isClosed_iwasawaANSubgroup R.isMaximalCompact.1 μ ν
      (ENNReal.ofReal ∘ f) hf.measurable.ennreal_ofReal hcov x
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : CompactSpace K := R.compactSpace_maximalCompact
  have hIntegral (a : G) :
      ENNReal.ofReal (∫ k : K, f ((k : G) * a) ∂dk) =
        ∫⁻ k : K, ENNReal.ofReal (f ((k : G) * a)) ∂dk :=
    ofReal_integral_eq_lintegral_ofReal
      ((hf.comp (continuous_subtype_val.mul_const a)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall fun k => hnonneg ((k : G) * a))
  have hi := hTranslate (borel K) ⟨rfl⟩ dk inferInstance
  rw [← hIntegral x] at hi
  have hr : ENNReal.ofReal (∫ k : K, f (k : G) ∂dk) =
      ∫⁻ k : K, ENNReal.ofReal (f (k : G)) ∂dk := by
    simpa only [mul_one] using hIntegral 1
  rw [← hr] at hi
  have he := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun k : K => hnonneg ((k : G) * x)))
    (integral_nonneg (fun k : K => hnonneg (k : G)))).mp hi
  simpa only [sphericalXi_eq_integral_iwasawaWeight, f, mul_assoc, mul_inv_cancel, mul_one,
    d.iwasawaWeight_coe_compact, one_mul] using he

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
