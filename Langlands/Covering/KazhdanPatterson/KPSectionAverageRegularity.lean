import Langlands.Covering.GenuineArchimedeanIntegral
import Langlands.Covering.KazhdanPatterson.KPCoverBorelInducedLaw
import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw
import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningFubini

/-! # Smoothness and compact finiteness of the star average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Set Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (H : ∀ v, Subgroup (D.localCocycle v).Extension)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "M" => kpPowerCenterPreimage D c
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "Hs" => kpAdelicLocalProduct D H
local notation "Q" => kpStarQuotient D c σ H

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace Q := borel Q
private local instance : BorelSpace Q := ⟨rfl⟩

set_option maxHeartbeats 800000 in
/-- The compact star average inherits the analytic conditions and the
power-center inducing law needed for the local flat families. -/
theorem kpSectionAverage_regularity
    (hH : IsKPLocalMaximalAbelianFamily D H) {ω : M →* ℂˣ} (hc : M ≤ Hs)
    (hT : Hs ≤ kpAdelicTorusPreimage D) (χ : Hs →* ℂˣ)
    (hχ : IsKPStarCharacter D c σ Hs hc ω χ)
    [CompactSpace Q] (μ : Measure Q) [IsFiniteMeasure μ] [SMulInvariantMeasure Hs Q μ]
    {f : E → ℂ} (hf : f ∈ Γ ω) (hK : IsInfiniteCompactFinite p f) :
    let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
    let ψ := kpSectionAverage p Hs S hB χ μ f
    Continuous ψ ∧ IsArchimedeanSmooth p ψ ∧ HasFiniteLevel p ψ ∧
      IsInfiniteCompactFinite p ψ ∧
      ∀ ν : Fin r → ℂ, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) (flatBorelFamily p ψ ν) := by
  let := D.adelic_isTopologicalGroup hOpen
  let hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  let ψ := kpSectionAverage p Hs S hB χ μ f
  have hlevel : HasFiniteLevel p ψ := by
    filter_upwards [hf.1.2.2.1] with k hk hfin g
    exact kpSectionAverage_mul_right_of_invariant D c σ H hT χ μ k (hk hfin) g
  have hcov := kpEisensteinSections_mul_of_mem_star D c σ hσ hOpen hπ hA ω Hs hc hB χ hχ hf
  have hfactor := continuous_kpSectionFactor p Hs hB hχ.1
    (continuous_borelHalfModulus_of_le_borelTorusPreimage hp.continuous hT hB)
  have hd (B : ArchimedeanGL.EnvelopingAlgebra K r) :
      Continuous (fun z : Q × E =>
        kpSectionAverageIntegrand p Hs S hB χ (envelopingDerivative p B f) z.2 z.1) :=
    continuous_kpSectionAverageIntegrand_prod (kpAdelicLocalProduct_mul_comm D H hH.2.1)
      (fun s hs => envelopingDerivative_left_mul hp.isOpenMap hf.1.2.1 B s _
        (hcov s hs))
      (adelicCoverEnvelopingDerivativePreservation K r E p hp f hf.1.2.1 hf.1.2.2.1 B).1
      hfactor
  have hsm : IsArchimedeanSmooth p ψ := by
    refine archimedeanSmooth_weightedIntegral_of_dominated_envelopingDerivatives (μ := μ)
      (fun q => (kpCosetRepresentative Hs S q : E))
      (fun q => (kpSectionFactor p Hs hB χ (kpCosetRepresentative Hs S q))⁻¹)
      hp hf.1.2.1 ?_ ?_
    · intro B e
      exact ((hd B).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · intro B C hC
      obtain ⟨b, hb⟩ := (isCompact_univ.prod hC).exists_bound_of_continuousOn (hd B).continuousOn
      exact ⟨fun _ => b, integrable_const _, fun q e he => hb (q, e) ⟨mem_univ _, he⟩⟩
  have hfin : IsInfiniteCompactFinite p ψ := by
    let C := infiniteCompactPreimage p
    let ρ := (Whittaker.rightTranslation ℂ E).comp C.subtype
    let W := FiniteVectors.orbitSpan ρ f
    let : FiniteDimensional ℂ W := hK
    have hW : W ≤ Γ ω := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      exact kpEisensteinSections_comp_mul_right D c hOpen hπ hA σ hσ hf b
    let W' := W.comap (Γ ω).subtype
    let : FiniteDimensional ℂ W' :=
      LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hW).symm
    let L := kpSectionAverageLinear D c hOpen hπ hA σ hσ H hT χ μ hH hχ
    change FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ ψ)
    apply Submodule.finiteDimensional_of_le (S₂ := W'.map L)
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    refine ⟨⟨ρ b f, hW (FiniteVectors.action_mem_orbitSpan ρ b f)⟩,
      FiniteVectors.action_mem_orbitSpan ρ b f, ?_⟩
    funext g
    exact kpSectionAverage_comp_mul_right p Hs S hB χ μ f b g
  refine ⟨continuous_of_archimedeanSmooth_of_hasFiniteLevel hp hsm hlevel, hsm, hlevel, hfin, ?_⟩
  intro ν
  apply (flatBorelFamily_inducedLaw_iff D c σ U ω ν ψ).mpr
  have hind := isBorelInducedLaw_kpSectionAverage D c hOpen hπ hA σ hσ H hT χ μ hH hχ hf
  refine ⟨fun m g => ?_, hind.2⟩
  simpa only [hχ.2.1 m] using hind.1 ⟨m, hc m.property⟩ g

end Langlands.KazhdanPatterson
