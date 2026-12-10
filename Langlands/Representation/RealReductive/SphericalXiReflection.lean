import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.SphericalXiIncrementLaw

/-! # Inversion and weighted Iwasawa increment reflection -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.LinearLieGroup Langlands.Shimura
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private realModularCharacter continuous_realModularCharacter from
  Langlands.Representation.RealReductive.ZeroGroupHaar

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

theorem modularCharacter_eq_one_of_cartan :
    letI := R.locallyCompactSpace
    ∀ g : G, modularCharacter g = 1 := by
  let := R.locallyCompactSpace
  let e : G ≃ₜ* G := ⟨R.cartan, R.continuous_cartan, by
    change Continuous R.cartan.symm
    rw [R.cartan_symm]
    exact R.continuous_cartan⟩
  intro g
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition 𝔸 G R).1
  obtain ⟨⟨k, X⟩, rfl⟩ := Φ.surjective g
  rw [show Φ (k, X) = R.cartanMap (k, X) from congrFun hΦ _, R.cartanMap_apply, map_mul]
  have h₀ := R.mem_zeroGroup_iff_abs.mp (R.maximalCompact_le_zeroGroup k.property)
    (realModularCharacter G)
    (continuous_realModularCharacter G)
  change |(modularCharacter (k : G) : ℝ)| = 1 at h₀
  have hk : modularCharacter (k : G) = 1 := by
    apply NNReal.coe_injective
    simpa only [abs_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_one] using h₀
  have hcartan : e (R.exp (X : R.lieAlgebra)) = (R.exp (X : R.lieAlgebra))⁻¹ := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    have := moduleNormedRing_completeSpace 𝔸
    change R.cartan (R.exp (X : R.lieAlgebra)) = _
    apply R.isEmbedding.injective
    rw [R.toUnits_cartan, R.cartanUnits_apply, map_inv, inv_inj]
    apply Units.ext
    rw [AlgebraInvolution.units_val, R.coe_toUnits_exp, involution_apply_exp,
      R.mem_pSpace.mp X.property]
  have hi := Langlands.Aubert.General.modularCharacter_continuousMulEquiv e
    (R.exp (X : R.lieAlgebra))
  rw [hcartan] at hi
  have hsq : modularCharacter (R.exp (X : R.lieAlgebra)) *
      modularCharacter (R.exp (X : R.lieAlgebra)) = 1 := by
    nth_rw 1 [← hi]
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [hk, one_mul]
  exact le_antisymm (mul_self_le_one_iff.mp hsq.le) (one_le_mul_self_iff.mp hsq.ge)

include R in
theorem isMulRightInvariant_haar [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : μ.IsMulRightInvariant := by
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  refine ⟨fun g => ?_⟩
  have h : modularCharacterFun g = 1 := R.modularCharacter_eq_one_of_cartan g
  rw [map_right_mul_eq_modularCharacterFun_smul μ g, h, one_smul]

variable {R}

namespace IwasawaCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

variable (d : R.IwasawaCoordinates)

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K

private theorem projection_mul_sub_projection (p : d.iwasawaANSubgroup) (x g : G) :
    d.projection (((p : G) * x) * g) - d.projection ((p : G) * x) =
      d.projection (x * g) - d.projection x := by
  obtain ⟨A, Y, hp⟩ := d.exists_exp_factors_iwasawaANSubgroup p
  simp only [hp, mul_assoc, d.projection_exp_split_mul, d.projection_exp_nilpotent_mul,
    add_sub_add_left_eq_sub]

private theorem integral_projection_reflection (g : G) (F : d.split → ℝ)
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
  have : μ.IsMulRightInvariant := R.isMulRightInvariant_haar μ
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

theorem _root_.Langlands.RealReductive.RealReductiveGroup.sphericalXi_inv (g : G) :
    sphericalXi d g⁻¹ = sphericalXi d g := by
  have h := d.integral_projection_reflection g (fun _ => 1) continuous_const (fun _ => zero_le_one)
  simpa only [sphericalXi_eq_integral_iwasawaWeight, mul_one] using h.symm

theorem integral_sphericalIncrement_neg (z : d.split)
    (F : d.split → ℝ) (hF : Continuous F) (hFp : ∀ X, 0 ≤ F X) :
    (∫ k, d.sphericalIncrementWeight z k * F (-d.sphericalIncrement z k) ∂dk) =
      ∫ k, d.sphericalIncrementWeight (-z) k * F (d.sphericalIncrement (-z) k) ∂dk := by
  have hexp : R.exp (z : R.lieAlgebra) = (R.exp (-(z : R.lieAlgebra)))⁻¹ := by
    rw [← R.exp_neg, neg_neg]
  simp only [sphericalIncrementWeight, sphericalIncrement, neg_neg, NegMemClass.coe_neg]
  rw [hexp, sphericalXi_inv d]
  simp_rw [div_mul_eq_mul_div, integral_div]
  rw [d.integral_projection_reflection _ F hF hFp]

end IwasawaCoordinates

end Langlands.RealReductive.RealReductiveGroup
