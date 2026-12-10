import Langlands.Representation.RealReductive.SphericalXiInversion

/-! # The weighted Iwasawa increment law -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open Langlands.LinearLieGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K

/-- The negative logarithmic `A`-coordinate of `k exp(-z)`. -/
def sphericalIncrement (z : d.split) (k : K) : d.split :=
  -d.projection ((k : G) * R.exp (-(z : R.lieAlgebra)))

/-- The Iwasawa weight of `k exp(-z)` normalized to have integral one on `K`. -/
def sphericalIncrementWeight (z : d.split) (k : K) : ℝ :=
  d.iwasawaWeight ((k : G) * R.exp (-(z : R.lieAlgebra))) /
    sphericalXi d (R.exp (-(z : R.lieAlgebra)))

theorem continuous_sphericalIncrement (z : d.split) : Continuous (d.sphericalIncrement z) :=
  (d.continuous_projection.comp (continuous_subtype_val.mul_const _)).neg

theorem continuous_sphericalIncrementWeight (z : d.split) :
    Continuous (d.sphericalIncrementWeight z) :=
  (d.continuous_iwasawaWeight.comp (continuous_subtype_val.mul_const _)).div_const _

theorem sphericalIncrementWeight_pos (z : d.split) (k : K) :
    0 < d.sphericalIncrementWeight z k :=
  div_pos (Real.exp_pos _) (sphericalXi_pos d _)

theorem integral_sphericalIncrementWeight (z : d.split) :
    ∫ k, d.sphericalIncrementWeight z k ∂dk = 1 := by
  simp_rw [sphericalIncrementWeight, integral_div, ← sphericalXi_eq_integral_iwasawaWeight,
    div_self (sphericalXi_pos d _).ne']

theorem sphericalIncrement_one (z : d.split) : d.sphericalIncrement z 1 = z := by
  change -d.projection (1 * R.exp (-(z : R.lieAlgebra))) = z
  have h := d.projection_exp_split_mul (-z) (1 : G)
  have hzero := d.projection_coe_compact (1 : K)
  change d.projection (1 : G) = 0 at hzero
  simp only [NegMemClass.coe_neg, mul_one, hzero, add_zero] at h
  rw [one_mul, h, neg_neg]

private theorem projection_mul_sub_projection (p : d.iwasawaANSubgroup) (x g : G) :
    d.projection (((p : G) * x) * g) - d.projection ((p : G) * x) =
      d.projection (x * g) - d.projection x := by
  obtain ⟨A, Y, hp⟩ := d.exists_exp_factors_iwasawaANSubgroup p
  simp only [hp, mul_assoc, d.projection_exp_split_mul, d.projection_exp_nilpotent_mul,
    add_sub_add_left_eq_sub]

private theorem integral_projection_reflection (hR : R.IsInnerType) (g : G) (F : d.split → ℝ)
    (hF : Continuous F) (hFp : ∀ X, 0 ≤ F X) :
    (∫ k : K, d.iwasawaWeight ((k : G) * g) * F (d.projection ((k : G) * g)) ∂dk) =
      ∫ k : K, d.iwasawaWeight ((k : G) * g⁻¹) * F (-d.projection ((k : G) * g⁻¹)) ∂dk := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let := d.isClosed_iwasawaANSubgroup.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  have : μ.IsMulRightInvariant := ⟨fun x => by
    rw [map_right_mul_eq_modularCharacterFun_smul μ x]
    have h : modularCharacterFun x = 1 := R.modularCharacter_eq_one hR x
    rw [h, one_smul]⟩
  let w := d.iwasawaWeight
  let φ : G → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (w x * w (x * g) * F (d.projection (x * g) - d.projection x))
  have hp (x : G) : 0 ≤ w x := Real.exp_nonneg _
  have hφ : Measurable φ :=
    ((d.continuous_iwasawaWeight.mul (d.continuous_iwasawaWeight.comp
      (continuous_id.mul_const g))).mul (hF.comp ((d.continuous_projection.comp
      (continuous_id.mul_const g)).sub d.continuous_projection))).measurable.ennreal_ofReal
  have hcov (p : d.iwasawaANSubgroup) (x : G) :
      φ ((p : G) * x) = (modularCharacter p : ℝ≥0∞) * φ x := by
    unfold φ w
    rw [d.projection_mul_sub_projection, mul_assoc (p : G) x g,
      d.iwasawaWeight_iwasawaANSubgroup_mul, d.iwasawaWeight_iwasawaANSubgroup_mul]
    have he :
        (w (p : G) * w x) * (w (p : G) * w (x * g)) *
          F (d.projection (x * g) - d.projection x) =
        w (p : G) ^ 2 * (w x * w (x * g) * F (d.projection (x * g) - d.projection x)) := by
      ring
    change ENNReal.ofReal _ = _
    rw [he, ← d.modularCharacter_iwasawaANSubgroup p, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  let inherited : MeasurableSpace K := Subtype.instMeasurableSpace
  have hInherited : @BorelSpace K _ inherited :=
    Subtype.borelSpace (fun x : G => x ∈ R.maximalCompact)
  have ht (s : MeasurableSpace K) (hs : @BorelSpace K _ s) :
      letI := s
      ∀ ν : Measure K, ν.IsHaarMeasure →
        (∫⁻ k : K, φ ((k : G) * g⁻¹) ∂ν) = ∫⁻ k : K, φ (k : G) ∂ν := by
    have heq : s = inherited := hs.measurable_eq.trans hInherited.measurable_eq.symm
    subst s
    intro ν hν
    exact CompactFactorization.lintegral_compact_mul_right_of_modular
      d.iwasawaANCompactHomeomorph d.iwasawaANCompactHomeomorph_apply
      d.isClosed_iwasawaANSubgroup R.isMaximalCompact.1 μ ν φ hφ hcov g⁻¹
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hi := ht (borel K) ⟨rfl⟩ dk inferInstance
  have hl (k : K) :
      φ (k : G) = ENNReal.ofReal (w ((k : G) * g) * F (d.projection ((k : G) * g))) := by
    simp only [φ, w, d.iwasawaWeight_coe_compact, one_mul, d.projection_coe_compact, sub_zero]
  have hr (k : K) : φ ((k : G) * g⁻¹) =
      ENNReal.ofReal (w ((k : G) * g⁻¹) * F (-d.projection ((k : G) * g⁻¹))) := by
    simp only [φ, mul_assoc, inv_mul_cancel, mul_one, w, d.projection_coe_compact,
      d.iwasawaWeight_coe_compact, zero_sub, one_mul]
  have hIntegral (a : G) (f : K → d.split) (hf : Continuous f) :
      ENNReal.ofReal (∫ k : K, w ((k : G) * a) * F (f k) ∂dk) =
        ∫⁻ k : K, ENNReal.ofReal (w ((k : G) * a) * F (f k)) ∂dk := by
    have hc := (d.continuous_iwasawaWeight.comp (continuous_subtype_val.mul_const a)).mul
      (hF.comp hf)
    exact ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun k => mul_nonneg (hp _) (hFp _))
  simp_rw [hr, hl] at hi
  have hleft := hIntegral g (fun k => d.projection ((k : G) * g))
    (d.continuous_projection.comp (continuous_subtype_val.mul_const g))
  have hright := hIntegral g⁻¹ (fun k => -d.projection ((k : G) * g⁻¹))
    ((d.continuous_projection.comp (continuous_subtype_val.mul_const g⁻¹)).neg)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => mul_nonneg (hp _) (hFp _)))
    (integral_nonneg (fun _ => mul_nonneg (hp _) (hFp _)))).mp
    (hleft.trans (hi.symm.trans hright.symm))

theorem integral_sphericalIncrement_reflection (hR : R.IsInnerType) (z : d.split)
    (F : d.split → ℝ) (hF : Continuous F) (hFp : ∀ X, 0 ≤ F X) :
    (∫ k, d.sphericalIncrementWeight z k * F (-d.sphericalIncrement z k) ∂dk) =
      ∫ k, d.sphericalIncrementWeight (-z) k * F (d.sphericalIncrement (-z) k) ∂dk := by
  have hexp : R.exp (z : R.lieAlgebra) = (R.exp (-(z : R.lieAlgebra)))⁻¹ := by
    rw [← R.exp_neg, neg_neg]
  simp only [sphericalIncrementWeight, sphericalIncrement, neg_neg, NegMemClass.coe_neg]
  rw [hexp, R.sphericalXi_inversion hR d]
  simp_rw [div_mul_eq_mul_div, integral_div]
  rw [d.integral_projection_reflection hR _ F hF hFp]

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
