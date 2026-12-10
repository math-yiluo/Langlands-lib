import Langlands.Covering.KazhdanPatterson.KPFactorizableSectionsStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw
import Langlands.Covering.KazhdanPatterson.KPSectionAverageFlatIntertwining

/-! # Weyl interchange for a flat section average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits permGL)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "π" => kpNumberFieldAdelicProjection D
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "P" => kpPowerCenterPreimage D c
local notation "T" => kpAdelicTorusPreimage D
local notation "V" => Fin r → ℂ
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ

/-- In the dominant chamber, the standard integral of the flat deformation of a
section average equals the Weyl-transformed height times the conjugate section
average of the height-normalized standard integral. -/
def KPSectionAverageNormalizedIntertwiningStatement : Prop :=
  letI := D.adelicTopology
  KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε →
  ∀ (ω : P →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ (H : ∀ q, Subgroup (D.localCocycle q).Extension), IsKPLocalMaximalAbelianFamily D H →
    let Hs := kpAdelicLocalProduct D H
    ∀ (hc : P ≤ Hs) (hT : Hs ≤ T) (χ : Hs →* ℂˣ),
      IsKPStarCharacter D c σ Hs hc ω χ →
    letI : MeasurableSpace (kpStarQuotient D c σ H) := borel _
    ∀ μ : Measure (kpStarQuotient D c σ H), IsProbabilityMeasure μ →
      SMulInvariantMeasure Hs (kpStarQuotient D c σ H) μ →
    ∀ (μA : @Measure (Adeles K) (borel (Adeles K))), IsCovolumeOneAdeleHaar μA →
    ∀ (w : Equiv.Perm (Fin r)) (H' : Subgroup E),
      H' = Hs.map (MulAut.conj (σ (permGL K w))).toMonoidHom →
    ∀ (hT' : H' ≤ T) (χ' : H' →* ℂˣ),
      (∀ (h : Hs) (h' : H'), (h' : E) = σ (permGL K w) * h * (σ (permGL K w))⁻¹ → χ' h' = χ h) →
    letI : MeasurableSpace (H' ⧸ Subgroup.subgroupOf S₀ H') := borel _
    ∀ (μ' : Measure (H' ⧸ Subgroup.subgroupOf S₀ H')), IsProbabilityMeasure μ' →
      SMulInvariantMeasure H' (H' ⧸ Subgroup.subgroupOf S₀ H') μ' →
    ∀ f ∈ Γ ω, ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ g : E,
      borelIntertwiningIntegral U μA w
        (flatBorelFamily π
          (kpSectionAverage π Hs S₀ (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ μ f) ν) g =
      borelIwasawaHeightCharacter (ν ∘ w.symm) (π g) *
        kpSectionAverage π H' S₀ (hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ' μ'
          (kpNormalizedIntertwining D hOpen hπ hA σ hσ μA w (flatBorelFamily π f ν) ν) g

set_option maxHeartbeats 1400000 in
theorem kpSectionAverageNormalizedIntertwining :
    KPSectionAverageNormalizedIntertwiningStatement D c hOpen hπ hA σ hσ ε := by
  let := D.adelicTopology
  intro hFact ω l hω hl H hH Hs hc hT χ hχ μ hμ hμinv μA hμA w H' hH'
    hT' χ' htransport μ' hμ' hμ'inv f hf ν hν g
  let a := σ (permGL K w)
  let ν' : V := ν ∘ w.symm
  let χω := kpEisensteinTwist D c ν ω
  let χν := χ * borelTorusTwist hT ν
  let χν' := χ' * borelTorusTwist hT' ν'
  let fν := flatBorelFamily π f ν
  let M := kpNormalizedIntertwining D hOpen hπ hA σ hσ μA w fν ν
  have htransportν (h : Hs) (h' : H') (heq : (h' : E) = a * h * a⁻¹) :
      χν' h' = χν h := by
    have hback : a⁻¹ * (h' : E) * a = h := by rw [heq]; group
    obtain ⟨t, ht⟩ := mem_borelTorusPreimage_iff.mp (hT' h'.2)
    have ha : π a = permGL (Adeles K) w := (U).map_permGL w
    have hdiag : π h = diagonalMatrixUnits (Adeles K) (t ∘ w) := by
      calc
        _ = π (a⁻¹ * h' * a) := congrArg π hback.symm
        _ = _ := by
          rw [map_mul, map_mul, map_inv, ha, ht, permGL_inv_mul_diagonalMatrixUnits_mul]
    apply Units.ext
    rw [show χν' h' = χ' h' * borelTorusTwist hT' ν' h' from rfl,
      show χν h = χ h * borelTorusTwist hT ν h from rfl,
      Units.val_mul, Units.val_mul, htransport h h' heq, borelTorusTwist_apply hT' ν' ht,
      borelTorusTwist_apply hT ν hdiag, borelHeightCharacter_comp_perm]
    rfl
  have hωtw : IsKPEisensteinCharacter D c σ ε χω := hω.twist D c hOpen hπ hσ ν
  have hχtw : IsKPStarCharacter D c σ Hs hc χω χν := hχ.twist D c hOpen hπ σ hσ hT ν
  have hfν : fν ∈ Γ χω := flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν
  obtain ⟨_, _, _, _, hinter, _⟩ := hFact χω hωtw H hH hc hT χν hχtw μ hμ hμinv
  have heq := hinter _ (hl.twist D c ν) hν μA hμA w H' hH' hT' χν' htransportν
    μ' hμ' hμ'inv fν hfν g
  have hflat : borelIntertwiningIntegral U μA w fν = flatBorelFamily π M ν' := by
    funext x
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (π x)
    rw [isFlatBorelFamily_flatBorelFamily π M ν' x t ht]
    exact borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ
      μA w fν ν ht
  let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  let hB' := hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  let : MeasurableSpace (kpStarQuotient D c σ H) := borel _
  let : MeasurableSpace (H' ⧸ Subgroup.subgroupOf S₀ H') := borel _
  change borelIntertwiningIntegral U μA w (kpSectionAverage π Hs S₀ hB χν μ fν) g =
    kpSectionAverage π H' S₀ hB' χν' μ' (borelIntertwiningIntegral U μA w fν) g at heq
  rw [hflat] at heq
  unfold χν χν' fν at heq
  rw [kpSectionAverage_flatBorelFamily hT hB χ μ f ν,
    kpSectionAverage_flatBorelFamily hT' hB' χ' μ' M ν',
    flatBorelFamily_eq_borelIwasawaHeightCharacter] at heq
  exact heq

end Langlands.KazhdanPatterson
