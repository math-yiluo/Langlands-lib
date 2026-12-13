import Langlands.Covering.KazhdanPatterson.KPStarArchimedeanGridSection
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties
import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw

/-! # Compact finiteness of an averaged star section -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory NumberField _root_.Topology
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "G" => D.cocycle.Extension
local notation "π" => kpNumberFieldAdelicProjection D

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

private local instance : TopologicalSpace G := D.adelicTopology

variable (c : ℤ) (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (H : ∀ v, Subgroup (D.localCocycle v).Extension)
  (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
  (χ : kpAdelicLocalProduct D H →* ℂˣ)

local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "Q" => kpStarQuotient D c σ H
local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)

private local instance : MeasurableSpace Q := borel Q

variable (μ : Measure (kpStarQuotient D c σ H))
open Langlands.GeneralLinear Langlands.Global.AdelicBlockDeterminantCharacter
local notation "M" => kpPowerCenterPreimage D c
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "avg" => kpSectionAverage π (kpAdelicLocalProduct D H)
  (kpRationalPowerCenterSubgroup D c σ) hB χ μ

/-- The compact star average preserves compact finiteness at infinity, the smooth
power-center induction law and the action of the coefficient group. -/
def KPStarCompactFiniteStatement : Prop :=
  CompactSpace Q → IsFiniteMeasure μ → SMulInvariantMeasure (kpAdelicLocalProduct D H) Q μ →
  IsKPLocalMaximalAbelianFamily D H →
  ∀ (hc : M ≤ kpAdelicLocalProduct D H) (ω : M →* ℂˣ) (ε : A →* ℂˣ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPStarCharacter D c σ _ hc ω χ →
  ∀ f ∈ Γ ω, IsInfiniteCompactFinite π f →
    avg f ∈ borelInducedFunctions π U M (kpPowerCenterPreimage_le_borelPreimage D c) ω ∧
    IsGenuine (inl D.cocycle) ε (avg f) ∧ IsInfiniteCompactFinite π (avg f)

set_option maxHeartbeats 850000 in
theorem kpStarCompactFinite : KPStarCompactFiniteStatement D hOpen hπ c hA σ hσ H hT χ μ := by
  intro hQ hμ hinv hH hc ω ε hω hχ f hf hfin
  let : CompactSpace Q := hQ
  let : IsFiniteMeasure μ := hμ
  have hmem : avg f ∈ borelInducedFunctions π U M (kpPowerCenterPreimage_le_borelPreimage D c) ω := by
    have h := (kpStarArchimedeanGridSection D c hOpen hπ hA σ hσ H hH hQ hc hT χ ω hχ μ hμ hinv
      f hf 1).1
    rwa [map_one, Module.End.one_apply] at h
  refine ⟨hmem, ?_, ?_⟩
  · have htor := ((mem_borelInducedFunctions π U _ _ ω (avg f)).mp hmem).2.2.2.1
    intro a e
    let m : M := ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D c a⟩
    let mB : borelPreimage π := ⟨m, kpPowerCenterPreimage_le_borelPreimage D c m.2⟩
    have hm : (π).subgroupComap _ mB = 1 := Subtype.ext (kpNumberFieldAdelicProjection_inl D a)
    have hmod : borelHalfModulus π mB = 1 := by
      change (parabolicHalfCharacter K (BlockShape.singletons r)).toMonoidHom
        ((π).subgroupComap _ mB) = 1
      rw [hm, map_one]
    change avg f ((m : G) * e) = _
    rw [htor m e, show ω m = ε a from hω.2.1 a, show
      borelHalfModulus π ⟨m, kpPowerCenterPreimage_le_borelPreimage D c m.2⟩ = 1 from hmod]
    simp
  · let B := infiniteCompactPreimage π
    let ρ := (Whittaker.rightTranslation ℂ G).comp B.subtype
    let W := FiniteVectors.orbitSpan ρ f
    let : FiniteDimensional ℂ W := hfin
    have hW : W ≤ Γ ω := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      exact kpEisensteinSections_comp_mul_right D c hOpen hπ hA σ hσ hf b
    let W' := W.comap (Γ ω).subtype
    let : FiniteDimensional ℂ W' :=
      LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hW).symm
    let L := kpSectionAverageLinear D c hOpen hπ hA σ hσ H hT χ μ hH hχ
    change FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ (avg f))
    apply Submodule.finiteDimensional_of_le (S₂ := W'.map L)
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    refine ⟨⟨ρ b f, hW (FiniteVectors.action_mem_orbitSpan ρ b f)⟩,
      FiniteVectors.action_mem_orbitSpan ρ b f, ?_⟩
    funext g
    exact kpSectionAverage_comp_mul_right π _ _ hB χ μ f b g

end Langlands.KazhdanPatterson
