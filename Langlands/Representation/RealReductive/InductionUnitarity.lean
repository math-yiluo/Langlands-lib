import Langlands.Representation.RealReductive.ParabolicModularCharacter
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Analysis.Local.CompactFactorizationRightModular
import Langlands.Representation.RealReductive.InductionUnitaryStatement

/-!
# Unitarity of normalized parabolic induction

For a linear real reductive group `R` of inner type, a parabolic pair `P`, a unitary
representation `σ` of `M` and an imaginary exponent `ν`, the normalized induced representation
`P.normalizedInduction σ ν` is unitary (`isUnitary_normalizedInduction`; Knapp 1986, §VII.2,
property (1), printed pp. 169–170). This proves `InductionUnitaryStatement`
(`inductionUnitaryStatement`).

For a smooth vector `F`, the function `ψ(y) = ‖F(y⁻¹)‖²` on `G` satisfies
`ψ(s y) = Δ(s) ψ(y)` for `s ∈ M A N`, where `Δ(m exp(H) n) = e^{2ρ(H)}` is the modular
character of `M A N` (`modularCharacter_inducingSubgroup`): this uses `Re ν = 0` and the
unitarity of `σ`. Since `G` is unimodular (inner type) and `G = (M A N) K`, the integral of `ψ`
over `K` is invariant under right translation
(`CompactFactorization.lintegral_compact_mul_right_of_modular_hom`). Together with the
inversion invariance of the Haar measure of `K` this gives `‖π(g) F‖ = ‖F‖` on the smooth
vectors, and by density and polarization the action preserves inner products.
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

namespace RealReductiveGroup

/-- The normalized Haar measure of the compact group `K` is invariant under inversion. -/
theorem isInvInvariant_maximalCompactHaar (R : RealReductiveGroup 𝔸 G) :
    R.maximalCompactHaar.IsInvInvariant := by
  let := R.t2Space
  refine ⟨?_⟩
  have hc := isMulLeftInvariant_eq_smul R.maximalCompactHaar.inv R.maximalCompactHaar
  have hu := congrArg (fun μ : Measure R.maximalCompact => μ Set.univ) hc
  simp only [Measure.inv_apply, Set.inv_univ, measure_univ, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  have h1 : haarScalarFactor R.maximalCompactHaar.inv R.maximalCompactHaar = 1 :=
    ENNReal.coe_eq_one.mp hu.symm
  rw [hc, h1, one_smul]

end RealReductiveGroup

namespace ParabolicPair

variable (P : ParabolicPair R) {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- For unitary `σ` and imaginary `ν`, the inducing representation `σ ⊗ e^{ν + ρ} ⊗ 1` of
`M A N` multiplies norms by `e^{ρ(H)}` at `m exp(H) n`. -/
theorem norm_inducingRep_apply (hσ : σ.IsUnitary) (hν : ∀ H : P.splitPart, (ν H).re = 0)
    (s : P.inducingSubgroup) (x : σ.Space) :
    ‖P.inducingRep σ ν s x‖ = Real.exp (P.rho (P.splitCoord (P.inducingLevi s))) * ‖x‖ := by
  rw [inducingRep_apply, _root_.smul_apply, norm_smul, Complex.norm_exp,
    Complex.add_re, hν, zero_add, Complex.ofReal_re]
  congr 1
  have h := hσ (P.zeroLeviPart (P.inducingLevi s)) x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖σ.action (P.zeroLeviPart (P.inducingLevi s)) x‖ ^ 2 = ‖x‖ ^ 2 := by
    exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

variable (σ ν)

/-- **The `L²(K)`-norm of a smooth vector is invariant under left translation**: for unitary
`σ`, imaginary `ν` and `R` of inner type, `∫_K ‖F(g k)‖² dk = ∫_K ‖F(k)‖² dk`. -/
theorem lintegral_enorm_rpow_mul_left (hR : R.IsInnerType) (hσ : σ.IsUnitary)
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
    have h : modularCharacterFun x = 1 := R.modularCharacter_eq_one hR x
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
theorem norm_normalizedInductionEmbed_translation (hR : R.IsInnerType) (hσ : σ.IsUnitary)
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
  rw [P.lintegral_enorm_rpow_mul_left σ ν hR hσ hν F.2 g⁻¹]

/-- **Normalized induction is unitary** for a group of inner type, unitary inducing data `σ`
and an imaginary exponent `ν` (Knapp 1986, §VII.2, property (1), printed pp. 169–170). -/
theorem isUnitary_normalizedInduction (hR : R.IsInnerType) (hσ : σ.IsUnitary)
    (hν : ∀ H : P.splitPart, (ν H).re = 0) : (P.normalizedInduction σ ν).IsUnitary := by
  intro g
  have hnorm : ∀ x : (P.normalizedInduction σ ν).Space,
      ‖(P.normalizedInduction σ ν).action g x‖ = ‖x‖ := by
    intro x
    refine (P.denseRange_normalizedInductionEmbed σ ν).induction_on x
      (isClosed_eq (continuous_norm.comp ((P.normalizedInduction σ ν).action g).continuous)
        continuous_norm) fun F => ?_
    rw [normalizedInduction_action_embed]
    exact P.norm_normalizedInductionEmbed_translation σ ν hR hσ hν g F
  let T : (P.normalizedInduction σ ν).Space →ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space :=
    ⟨((P.normalizedInduction σ ν).action g).toLinearMap, hnorm⟩
  exact fun x y => T.inner_map_map x y

end ParabolicPair

/-- **Unitarity of normalized parabolic induction**: `InductionUnitaryStatement` holds. -/
theorem inductionUnitaryStatement : InductionUnitaryStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P hR σ ν hσ hν
  exact P.isUnitary_normalizedInduction σ ν hR hσ hν

end Langlands.RealReductive
