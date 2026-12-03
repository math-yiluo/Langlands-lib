import Langlands.Global.AdelicRelativeTruncationGammaTermAssembly

/-! # The `Γ'` terms of a truncated Levi pairing are polynomial exponential, given integrability

This module proves `RelativeTruncationGammaTermIntegrableStatement →
RelativeTruncationGammaTermPolyExpStatement`: once the unfolded Levi integrand of a term of Arthur's
`Γ'` expansion is known to be integrable, the Levi pairing of the term is polynomial exponential with
the exponents `relativeGammaTermExponent` (Arthur 1981, *The trace formula in invariant form*, §2,
pp.15–17). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

/-- The discrete quotient measure is linear in the measure on the group. -/
theorem discreteQuotientMeasure_smul {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Γ : Subgroup H} (hΓ : IsDiscrete (Γ : Set H)) (c : ℝ≥0)
    (ν : Measure H) :
    discreteQuotientMeasure Γ hΓ (c • ν) = c • discreteQuotientMeasure Γ hΓ ν := by
  unfold discreteQuotientMeasure quotientMeasure
  rw [Measure.restrict_smul, Measure.map_smul]
  exact (measurable_mk Γ).aemeasurable

end Langlands.Global.LeftCosetSpace

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **The `Γ'` terms of a truncated Levi pairing are polynomial exponential, given the
integrability of the unfolded integrand.** With the threshold `c₀` of
`RelativeTruncationGammaTermIntegrableStatement` and the budget
`l = 2^{|Δ_0|} b² (b² 2^{|Δ_0|} (2n + 1) + 1)`, the conclusion of
`RelativeTruncationGammaTermPolyExpStatement` holds. The sum over `R(F) \ Q(F)` is unfolded
(`integral_relativeCosets_unfold`); the Haar measure on `M_Q(𝔸)¹` is a positive multiple of the
canonical one; and the unfolded integral is polynomial exponential by
`leviIntegral_mem_polyExpSpace`. -/
theorem relativeTruncationGammaTermPolyExp_of_integrable
    (h : RelativeTruncationGammaTermIntegrableStatement) :
    RelativeTruncationGammaTermPolyExpStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 D hρ K hKmax hK₀ hKS hpos N d rho hsmooth hrho Kinf
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hc₀⟩ := h F G T i ν hG hi hν D hρ K hKmax hK₀ hKS hpos rho hsmooth hrho
  refine ⟨c₀, fun b n => ⟨2 ^ (simpleFinset ν hG hi).card * (b * b) *
    (b * b * (2 ^ (simpleFinset ν hG hi).card * (n + n + 1)) + 1), ?_⟩⟩
  intro SQ hSQ SR hRQ μM hμM μMQ φ ψ hφ hψ k k' hk hk' lam lam' f f' hf hf' hdec hdec' A g T₁
    hT₁
  have hle : 𝓕.finsetIndex SR ≤ 𝓕.finsetIndex SQ := by
    change (SR : Set (characterLattice T)) ∩ simpleRelativeRoots i ν ⊆
      (SQ : Set (characterLattice T)) ∩ simpleRelativeRoots i ν
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hintμ := hc₀ SQ hSQ SR hRQ hle μM hμM φ ψ hφ hψ g T₁ hT₁
  have hφc : Continuous φ := hφ.2.1.1
  have hψc : Continuous ψ := hψ.2.1.1
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  -- the Haar measure on `M_Q(𝔸)¹`
  set s := Measure.haarScalarFactor μM
    (Measure.haar : Measure (normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))) with hsdef
  have hμs : μM = s • (Measure.haar : Measure (normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))) :=
    Measure.isMulLeftInvariant_eq_smul μM Measure.haar
  have hs0 : s ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μM Measure.haar).ne'
  have hdisc : LeftCosetSpace.discreteQuotientMeasure
      (parabolicRationalNormOneSubgroup ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).p
        (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (𝓕.finsetIndex SR) hle)))
      (isDiscrete_parabolicRationalNormOneSubgroup _) μM =
      s • LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _) := by
    rw [hμs]
    exact LeftCosetSpace.discreteQuotientMeasure_smul _ _ _
  have hint : ∀ X : V T, Integrable (fun x : LeftCosetSpace
      (parabolicRationalNormOneSubgroup ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).p
        (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (𝓕.finsetIndex SR) hle))) =>
        relativeTruncation hG hi D hK₀ hρ SR T₁ φ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK₀ hρ (map F (𝓕.M (𝓕.finsetIndex SQ)) G
              (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g) - T₁) X : ℂ) *
          (starRingEnd ℂ) (ψ (map F (𝓕.M (𝓕.finsetIndex SQ)) G
            (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
            (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g)))
      (LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _)) := by
    intro X
    have h1 := hintμ X
    rw [hdisc] at h1
    exact (integrable_smul_measure (c := (s : ℝ≥0∞)) (by exact_mod_cast hs0)
      ENNReal.coe_ne_top).mp h1
  have hmem := leviIntegral_mem_polyExpSpace hG hi hν D hK₀ hρ hSQ hRQ hle T₁ hφc hφ.1 hψc hψ.1
    hf hf' hdec hdec' g hint
  refine ⟨fun X => ((s : ℝ) : ℂ) * ∫ x : LeftCosetSpace
      (parabolicRationalNormOneSubgroup ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).p
        (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (𝓕.finsetIndex SR) hle))),
        relativeTruncation hG hi D hK₀ hρ SR T₁ φ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK₀ hρ (map F (𝓕.M (𝓕.finsetIndex SQ)) G
              (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g) - T₁) X : ℂ) *
          (starRingEnd ℂ) (ψ (map F (𝓕.M (𝓕.finsetIndex SQ)) G
            (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
            (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g))
        ∂(LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _)),
    ?_, fun X => ?_⟩
  · have h1 := Langlands.Analysis.isPolyExpWithin_of_mem_polyExpSpace
      (Submodule.smul_mem _ ((s : ℝ) : ℂ) hmem)
    rw [range_gammaTermExponents] at h1
    refine (h1.congr fun X => rfl).mono_bound ?_
    have hcard := card_gammaTermExponentIndex_le SR SQ k k'
    have hSQc : SQ.card ≤ (simpleFinset ν hG hi).card := Finset.card_le_card hSQ
    have hdc : Fintype.card (SQ \ SR : Finset (characterLattice T)) ≤
        (simpleFinset ν hG hi).card := by
      rw [Fintype.card_coe]
      exact (Finset.card_le_card Finset.sdiff_subset).trans hSQc
    have hkk : k * k' ≤ b * b := Nat.mul_le_mul hk hk'
    have h2 : 2 ^ SQ.card ≤ 2 ^ (simpleFinset ν hG hi).card := Nat.pow_le_pow_right (by norm_num) hSQc
    have h3 : 2 ^ Fintype.card (SQ \ SR : Finset (characterLattice T)) ≤
        2 ^ (simpleFinset ν hG hi).card := Nat.pow_le_pow_right (by norm_num) hdc
    refine Nat.mul_le_mul (hcard.trans (Nat.mul_le_mul h2 hkk)) (Nat.add_le_add_right ?_ 1)
    exact Nat.mul_le_mul hkk (Nat.mul_le_mul h3 le_rfl)
  · have hSQΔ : (SQ : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
      fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
    have hφR := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφ.1).1
    have hφU := fun S (hS : S ⊆ SR) =>
      (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφ.1).2
    have hψQ := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl hψ.1).1
    have hFm : Measurable fun z : AdelicGroupPoints F G =>
        relativeTruncation hG hi D hK₀ hρ SR T₁ φ z *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK₀ hρ z - T₁) X : ℂ) :=
      (measurable_relativeTruncation hG hi hν D hK₀ hρ hSR T₁ hφc.measurable hφU).mul
        (measurable_gammaPrime_height hG hi D hK₀ hρ hRQ hSQ T₁ X)
    obtain ⟨hI, hE⟩ := integral_relativeCosets_unfold hG hi hν hSQ hRQ hle μM hFm hψc.measurable
      (relativeTruncation_mul_gammaPrime_rationalParabolic_mul hG hi hν D hK₀ hρ hRQ hSQ T₁ X hφR)
      hψQ g (hintμ X)
    refine ⟨hI, hE.trans ?_⟩
    rw [hdisc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end Langlands.Global
