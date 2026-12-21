import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.SphericalXiReflection

/-!
# Isometric action on normalized induction at imaginary parameters

The compact restriction norm argument of `InductionUnitarity` applies to all
real reductive groups here by Cartan unimodularity, including disconnected groups.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

universe u v w

namespace Langlands.RealReductive

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual)

/-- Integrating the squared norm over the compact subgroup gives the same
value on every left translate of a smooth section. -/
theorem lintegral_enorm_rpow_mul_left_of_cartan (hσ : σ.IsUnitary)
    (hν : ∀ H : P.splitPart, (ν H).re = 0) {F : G → σ.Space}
    (hF : F ∈ P.normalizedInductionSmooth σ ν) (g : G) :
    ∫⁻ k, ‖F (g * k)‖ₑ ^ (2 : ℝ) ∂R.maximalCompactHaar =
      ∫⁻ k, ‖F k‖ₑ ^ (2 : ℝ) ∂R.maximalCompactHaar := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : SecondCountableTopology P.inducingSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableSpace P.inducingSubgroup := borel P.inducingSubgroup
  have : BorelSpace P.inducingSubgroup := ⟨rfl⟩
  have := R.isInvInvariant_maximalCompactHaar
  let μ : Measure G := haar
  have : μ.IsMulRightInvariant := ⟨fun x => by
    rw [map_right_mul_eq_modularCharacterFun_smul μ x]
    have h : modularCharacterFun x = 1 := R.modularCharacter_eq_one_of_cartan x
    rw [h, one_smul]⟩
  let ψ : G → ℝ≥0∞ := fun y => ‖F y⁻¹‖ₑ ^ (2 : ℝ)
  have hFc := continuous_of_mem_normalizedInductionSmooth hF
  have hψ : Measurable ψ :=
    ((hFc.comp continuous_inv).enorm.measurable).pow_const _
  have hcov (s : P.inducingSubgroup) (y : G) :
      ψ (P.inducingSubgroup.subtype s * y) = (modularCharacter s : ℝ≥0∞) * ψ y := by
    have hs : (P.inducingSubgroup.subtype s * y)⁻¹ = y⁻¹ * ((s⁻¹ : P.inducingSubgroup) : G) := by
      simp
    simp only [ψ]
    rw [hs, P.apply_mul_inducing_of_mem_normalizedInductionSmooth (hF := hF), inv_inv,
      ← ofReal_norm, P.norm_inducingRep_apply hσ hν,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.exp_mul, ← ENNReal.ofReal_coe_nnreal, P.modularCharacter_inducingSubgroup, mul_comm _ (2 : ℝ)]
  have hPK (y : G) : ∃ s : P.inducingSubgroup, ∃ k ∈ R.maximalCompact,
      P.inducingSubgroup.subtype s * k = y := by
    obtain ⟨k, s, hks⟩ := P.exists_compact_mul_inducing y⁻¹
    refine ⟨s⁻¹, (k : G)⁻¹, R.maximalCompact.inv_mem k.2, ?_⟩
    rw [Subgroup.coe_subtype, Subgroup.coe_inv, ← mul_inv_rev, hks, inv_inv]
  have hInherited : @BorelSpace R.maximalCompact _ Subtype.instMeasurableSpace :=
    Subtype.borelSpace (fun x : G => x ∈ R.maximalCompact)
  have ht (m : MeasurableSpace R.maximalCompact) (hm : @BorelSpace R.maximalCompact _ m) :
      letI := m
      ∀ η : Measure R.maximalCompact, η.IsHaarMeasure → ∀ y : G,
        (∫⁻ k : R.maximalCompact, ψ ((k : G) * y) ∂η) = ∫⁻ k : R.maximalCompact, ψ (k : G) ∂η := by
    have heq : m = Subtype.instMeasurableSpace :=
      hm.measurable_eq.trans hInherited.measurable_eq.symm
    subst m
    intro η hη y
    exact CompactFactorization.lintegral_compact_mul_right_of_modular_hom
      P.inducingSubgroup.subtype P.isClosed_inducingSubgroup.isClosedEmbedding_subtypeVal
      R.maximalCompact R.isMaximalCompact.1 hPK μ η ψ hψ hcov y
  have hi := ht (borel R.maximalCompact) ⟨rfl⟩ R.maximalCompactHaar inferInstance g⁻¹
  have e₁ : ∫⁻ k, ‖F (g * k)‖ₑ ^ (2 : ℝ) ∂R.maximalCompactHaar =
      ∫⁻ k, ψ ((k : G) * g⁻¹) ∂R.maximalCompactHaar := by
    rw [← lintegral_inv_eq_self (μ := R.maximalCompactHaar) (fun k => ψ ((k : G) * g⁻¹))]
    congr 1
    funext k
    simp only [ψ, Subgroup.coe_inv, mul_inv_rev, inv_inv]
  have e₂ : ∫⁻ k, ψ (k : G) ∂R.maximalCompactHaar =
      ∫⁻ k, ‖F k‖ₑ ^ (2 : ℝ) ∂R.maximalCompactHaar := by
    rw [← lintegral_inv_eq_self (μ := R.maximalCompactHaar) (fun k => ‖F (k : G)‖ₑ ^ (2 : ℝ))]
    congr 1
  rw [e₁, hi, e₂]

/-- **Left translation preserves the norm of the smooth vectors.** -/
theorem norm_normalizedInductionEmbed_translation_of_cartan (hσ : σ.IsUnitary)
    (hν : ∀ H : P.splitPart, (ν H).re = 0) (g : G) (F : P.normalizedInductionSmooth σ ν) :
    ‖P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F)‖ =
      ‖P.normalizedInductionEmbed σ ν F‖ := by
  have hc (F' : P.normalizedInductionSmooth σ ν) :
      AEStronglyMeasurable (fun k : R.maximalCompact => F'.1 k) R.maximalCompactHaar :=
    ((continuous_of_mem_normalizedInductionSmooth F'.2).comp
      continuous_subtype_val).aestronglyMeasurable
  change ‖(P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F) :
      Lp σ.Space 2 R.maximalCompactHaar)‖ =
    ‖(P.normalizedInductionEmbed σ ν F : Lp σ.Space 2 R.maximalCompactHaar)‖
  rw [coe_normalizedInductionEmbed, coe_normalizedInductionEmbed, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_normalizedInductionRestrict P σ ν _),
    eLpNorm_congr_ae (coeFn_normalizedInductionRestrict P σ ν F),
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hc _),
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hc F),
    ENNReal.toReal_ofNat]
  simp only [normalizedInductionTranslation_apply]
  rw [P.lintegral_enorm_rpow_mul_left_of_cartan σ ν hσ hν F.2 g⁻¹]

/-- The isometric automorphism given by the action of `g` on normalized induction. -/
def normalizedInductionIsometryEquiv (hσ : σ.IsUnitary)
    (hν : ∀ H : P.splitPart, (ν H).re = 0) (g : G) :
    (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space where
  toLinearEquiv :=
    { toLinearMap := ((P.normalizedInduction σ ν).action g).toLinearMap
      invFun := (P.normalizedInduction σ ν).action g⁻¹
      left_inv := fun x => by
        change ((P.normalizedInduction σ ν).action g⁻¹ * (P.normalizedInduction σ ν).action g) x = x
        rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun x => by
        change ((P.normalizedInduction σ ν).action g * (P.normalizedInduction σ ν).action g⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] }
  norm_map' x := by
    change ‖(P.normalizedInduction σ ν).action g x‖ = ‖x‖
    refine (P.denseRange_normalizedInductionEmbed σ ν).induction_on x
      (isClosed_eq (continuous_norm.comp ((P.normalizedInduction σ ν).action g).continuous)
        continuous_norm) fun F => ?_
    rw [normalizedInduction_action_embed]
    exact P.norm_normalizedInductionEmbed_translation_of_cartan σ ν hσ hν g F

@[simp] theorem normalizedInductionIsometryEquiv_apply (hσ : σ.IsUnitary)
    (hν : ∀ H : P.splitPart, (ν H).re = 0) (g : G) (x : (P.normalizedInduction σ ν).Space) :
    P.normalizedInductionIsometryEquiv σ ν hσ hν g x = (P.normalizedInduction σ ν).action g x := rfl

/-- Normalized induction of a unitary representation at an imaginary parameter is unitary. -/
theorem isUnitary_normalizedInduction_of_cartan (hσ : σ.IsUnitary)
    (hν : ∀ H : P.splitPart, (ν H).re = 0) : (P.normalizedInduction σ ν).IsUnitary :=
  fun g x y => (P.normalizedInductionIsometryEquiv σ ν hσ hν g).inner_map_map x y

end ParabolicPair
end Langlands.RealReductive
