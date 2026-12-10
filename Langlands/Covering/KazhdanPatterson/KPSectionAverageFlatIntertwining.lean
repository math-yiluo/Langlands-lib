import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPEisensteinRootTwist
import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningFubini
import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw

/-! # Flat deformation and absolute convergence of the section average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v

section Torus

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  {p : E →* AdelicGL K r} {H S : Subgroup E} (hT : H ≤ borelTorusPreimage p)

private theorem borelIwasawaHeightCharacter_torus_mul (ν : Fin r → ℂ) (h : H) (g : AdelicGL K r) :
    borelIwasawaHeightCharacter ν (p h * g) =
      (borelTorusTwist hT ν h : ℂ) * borelIwasawaHeightCharacter ν g := by
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal g
  have hp := map_eq_diagonalMatrixUnits_borelTorusCoordinates hT h
  have htg : IsBorelIwasawaDiagonal (p h * g) (borelTorusCoordinates hT h * t) := by
    rw [hp]
    exact ht.diagonal_mul _
  rw [borelIwasawaHeightCharacter_eq_borelHeightCharacter ν htg,
    borelIwasawaHeightCharacter_eq_borelHeightCharacter ν ht,
    borelTorusTwist_apply hT ν hp, borelHeightCharacter_mul]

set_option maxHeartbeats 800000 in
private theorem continuous_borelTorusTwist [TopologicalSpace E] (hp : Continuous p)
    (ν : Fin r → ℂ) : Continuous (borelTorusTwist hT ν) := by
  have hheight : Continuous (borelIwasawaHeightCharacter (K := K) ν) :=
    Continuous.uncurry_left (f := borelIwasawaHeightCharacter (K := K)) ν
      continuous_borelIwasawaHeightCharacter
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (1 : AdelicGL K r)
  have hne : borelIwasawaHeightCharacter (K := K) ν 1 ≠ 0 := by
    rw [borelIwasawaHeightCharacter_eq_borelHeightCharacter ν ht]
    exact borelHeightCharacter_ne_zero ν t
  have hval (h : H) : (borelTorusTwist hT ν h : ℂ) =
      borelIwasawaHeightCharacter ν (p h) / borelIwasawaHeightCharacter (K := K) ν 1 := by
    apply (eq_div_iff hne).2
    simpa only [mul_one] using (borelIwasawaHeightCharacter_torus_mul hT ν h 1).symm
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  change Continuous (fun h : H => (borelTorusTwist hT ν h : ℂ))
  simp_rw [hval]
  exact (hheight.comp (hp.comp continuous_subtype_val)).div_const _

/-- The factor from left multiplication by the representative of a torus coset
cancels the twist of the inducing character in the section average. -/
theorem kpSectionAverage_flatBorelFamily (hB : H ≤ borelPreimage p) (χ : H →* ℂˣ)
    [MeasurableSpace (H ⧸ S.subgroupOf H)] (μ : Measure (H ⧸ S.subgroupOf H))
    (f : E → ℂ) (ν : Fin r → ℂ) :
    kpSectionAverage p H S hB (χ * borelTorusTwist hT ν) μ (flatBorelFamily p f ν) =
      flatBorelFamily p (kpSectionAverage p H S hB χ μ f) ν := by
  funext g
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, kpSectionAverage, kpSectionAverage,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  let h := kpCosetRepresentative H S q
  change (kpSectionFactor p H hB (χ * borelTorusTwist hT ν) h)⁻¹ *
      flatBorelFamily p f ν ((h : E) * g) =
    borelIwasawaHeightCharacter ν (p g) * ((kpSectionFactor p H hB χ h)⁻¹ * f ((h : E) * g))
  have hfactor : kpSectionFactor p H hB (χ * borelTorusTwist hT ν) h =
      kpSectionFactor p H hB χ h * (borelTorusTwist hT ν h : ℂ) := by
    simp only [kpSectionFactor, MonoidHom.mul_apply, Units.val_mul]
    ring
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul,
    borelIwasawaHeightCharacter_torus_mul hT ν h, hfactor, mul_inv_rev]
  calc
    _ = borelIwasawaHeightCharacter ν (p g) * ((kpSectionFactor p H hB χ h)⁻¹ * f ((h : E) * g)) *
        ((borelTorusTwist hT ν h : ℂ)⁻¹ * (borelTorusTwist hT ν h : ℂ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (Units.ne_zero _), mul_one]

end Torus

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "π" => kpNumberFieldAdelicProjection D
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "E" => D.cocycle.Extension
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ

include hOpen hπ hσ in
/-- Twisting the inducing data on the power center and on the star subgroup
preserves the restriction and rational triviality required of a star character. -/
theorem IsKPStarCharacter.twist {H : Subgroup E} (hT : H ≤ kpAdelicTorusPreimage D)
    {hc : kpPowerCenterPreimage D c ≤ H} {ω : kpPowerCenterPreimage D c →* ℂˣ} {χ : H →* ℂˣ}
    (hχ : IsKPStarCharacter D c σ H hc ω χ) (ν : Fin r → ℂ) :
    IsKPStarCharacter D c σ H hc (kpEisensteinTwist D c ν ω) (χ * borelTorusTwist hT ν) := by
  let := D.adelicTopology
  refine ⟨hχ.1.mul (continuous_borelTorusTwist hT (kpNumberFieldAdelicProjection_continuous D hOpen hπ) ν),
    ?_, ?_⟩
  · intro m
    apply Units.ext
    have hm : π (⟨m, hc m.property⟩ : H) =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (kpPowerCenterCoordinates D c m) :=
      (kpPowerCenterCoordinates_spec D c m).symm
    rw [MonoidHom.mul_apply, Units.val_mul, hχ.2.1, kpEisensteinTwist_apply,
      borelTorusTwist_apply hT ν hm]
  · intro t h hh
    apply Units.ext
    have hd : π h = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (diagonalUnits K ∘ t) := by
      rw [hh, hσ]
      exact adelicGL_rational_diagonalMatrixUnits K r t
    rw [MonoidHom.mul_apply, hχ.2.2 t h hh, one_mul, Units.val_one, borelTorusTwist_apply hT ν hd]
    simp [borelHeightCharacter, IdeleAbsoluteValue.full_diagonalUnits]

section Integrability

variable (H : ∀ q, Subgroup (D.localCocycle q).Extension)
  (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D) (ε : A →* ℂˣ)

local notation "Hs" => kpAdelicLocalProduct D H
local notation "Q" => kpStarQuotient D c σ H
local notation "borelLe" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ

/-- The flat family through an averaged Eisenstein section has an integrable
intertwining integrand on the chamber of absolute convergence. -/
def KPSectionAverageFlatIntertwiningStatement : Prop :=
  letI := D.adelicTopology
  letI : MeasurableSpace Q := borel _
  letI : MeasurableSpace (Adeles K) := borel _
  CompactSpace Q → IsKPLocalMaximalAbelianFamily D H →
  ∀ (hc : kpPowerCenterPreimage D c ≤ Hs) (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (χ : Hs →* ℂˣ) (l : Fin r → ℝ),
    IsKPStarCharacter D c σ Hs hc ω χ →
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ (μ : Measure Q), IsFiniteMeasure μ →
    ∀ (μA : Measure (Adeles K)), IsCovolumeOneAdeleHaar μA →
    ∀ f ∈ Γ ω, ∀ ν ∈ kpEisensteinConvergenceSet l,
      ∀ (w : Equiv.Perm (Fin r)) (g : E),
        Integrable (borelIntertwiningIntegrand U w
          (flatBorelFamily π (kpSectionAverage π Hs S₀ borelLe χ μ f) ν) g)
          (Measure.pi fun _ : permutationInversions r w⁻¹ => μA)

set_option maxHeartbeats 1300000 in
theorem kpSectionAverageFlatIntertwining :
    KPSectionAverageFlatIntertwiningStatement D c hOpen hπ hA σ hσ H hT ε := by
  let := D.adelicTopology
  let : MeasurableSpace Q := borel _
  let : MeasurableSpace (Adeles K) := borel _
  intro hcomp hH hc ω χ l hχ hω hl μ hμ μA hμA f hf ν hν w g
  let : BorelSpace (Adeles K) := ⟨rfl⟩
  let := adeles_secondCountableTopology K
  let := adeles_locallyCompactSpace K
  let := hcomp
  let := hμ
  let := hμA.1
  let := D.adelic_isTopologicalGroup hOpen
  let := compactSpace_adeleQuotient K
  let fν := flatBorelFamily π f ν
  let χν := χ * borelTorusTwist hT ν
  have hfν : fν ∈ Γ (kpEisensteinTwist D c ν ω) :=
    flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν
  have hχν : IsKPStarCharacter D c σ Hs hc (kpEisensteinTwist D c ν ω) χν :=
    hχ.twist D c hOpen hπ σ hσ hT ν
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hcent : (π).ker ≤ Subgroup.center E := kpNumberFieldAdelicProjection_ker_le_center D
  have hpow : ∀ z ∈ (π).ker, z ^ n = 1 := kpNumberFieldAdelicProjection_ker_pow D hA
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := borelUnipotentSplitting hcent hpow (NeZero.pos n) hsurj
  have hL : IsCompatibleBorelLift U L.val :=
    isCompatibleBorelLift_splitting U (NeZero.pos n) hcent hpow hsurj
  have hLc := continuous_borelUnipotentSplitting (NeZero.pos n) hcent hpow hsurj hp
  have hcomm := kpAdelicLocalProduct_mul_comm D H hH.2.1
  have hleft := kpEisensteinSections_mul_of_mem_star D c σ hσ hOpen hπ hA _ Hs hc borelLe χν hχν hfν
  have hfactor := continuous_kpSectionFactor (p := π) (H := Hs) (hB := borelLe) hχν.1
    (continuous_borelHalfModulus_of_le_borelTorusPreimage hp.continuous hT borelLe)
  obtain ⟨M, _, hM⟩ := (kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ
    hω hl hf).flatBorelFamily D ν
  have hint := integrable_kpSectionIntertwiningIntegrand U w hp.continuous hcomm hleft
    hfν.1.1 hfactor L.val hL hLc L.property (fun i => l i + (ν i).re) hν hM μ μA hμA g
  rw [← kpSectionAverage_flatBorelFamily (S := S₀) hT borelLe χ μ f ν]
  exact hint.integral_prod_right

end Integrability

end Langlands.KazhdanPatterson
