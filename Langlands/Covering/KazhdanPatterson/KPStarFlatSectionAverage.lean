import Langlands.Covering.KazhdanPatterson.KPSectionAverageFlatIntertwining
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPFactorizableSectionsStatement

/-! # Section averages of flat families -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField KTheory
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic
open GroupScheme.GeneralLinear (diagonalMatrixUnits permGL)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

section Average

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  (p : E →* AdelicGL K r) (H S : Subgroup E) (hB : H ≤ borelPreimage p)
  (hT : H ≤ borelTorusPreimage p) (χ : H →* ℂˣ)
  [MeasurableSpace (H ⧸ S.subgroupOf H)]
  (μ : Measure (H ⧸ S.subgroupOf H))

variable {p H} in
/-- The inducing character of the flat deformation of a star section. -/
def kpStarFlatCharacter (hT : H ≤ borelTorusPreimage p) (χ : H →* ℂˣ)
    (ν : Fin r → ℂ) : H →* ℂˣ :=
  χ * borelTorusTwist hT ν

end Average

section Twist

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "G" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c

section Intertwining

variable (hA : ∀ a : A, a ^ n = 1) {ε : A →* ℂˣ}
  (H : ∀ v, Subgroup (D.localCocycle v).Extension)

local notation "Hs" => kpAdelicLocalProduct D H
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ

local instance coverTopology : TopologicalSpace G := D.adelicTopology
local instance adeleMeasurableSpace : MeasurableSpace (Adeles K) := borel _
local instance quotientMeasurableSpace (L : Subgroup G) :
    MeasurableSpace (L ⧸ Subgroup.subgroupOf S₀ L) := borel _

set_option maxHeartbeats 950000 in
/-- On the dominant chamber, the height-normalized intertwining integral of a
flat star section is the conjugate section average of the height-normalized
intertwining integral in the first realization. -/
theorem kpNormalizedIntertwining_kpSectionAverage
    (hfact : KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε)
    {ω : M →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω)
    {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D c ω l)
    (hH : IsKPLocalMaximalAbelianFamily D H) (hc : M ≤ Hs)
    (hT : Hs ≤ kpAdelicTorusPreimage D) (χ : Hs →* ℂˣ)
    (hχ : IsKPStarCharacter D c σ Hs hc ω χ)
    (μ₀ : Measure (Hs ⧸ Subgroup.subgroupOf S₀ Hs)) (hμ₀ : IsProbabilityMeasure μ₀)
    (hμ₀inv : SMulInvariantMeasure Hs (Hs ⧸ Subgroup.subgroupOf S₀ Hs) μ₀)
    (w : Equiv.Perm (Fin r)) (H' : Subgroup G)
    (hH' : H' = Subgroup.map (MulAut.conj (σ (permGL K w))).toMonoidHom Hs)
    (hT' : H' ≤ kpAdelicTorusPreimage D) (χ' : H' →* ℂˣ)
    (hχ' : ∀ (h : Hs) (h' : H'),
      (h' : G) = σ (permGL K w) * h * (σ (permGL K w))⁻¹ → χ' h' = χ h)
    (μ₁ : Measure (H' ⧸ Subgroup.subgroupOf S₀ H')) (hμ₁ : IsProbabilityMeasure μ₁)
    (hμ₁inv : SMulInvariantMeasure H' (H' ⧸ Subgroup.subgroupOf S₀ H') μ₁)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    {f : G → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (ν : Fin r → ℂ) (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re)) :
    kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w
      (flatBorelFamily p
        (kpSectionAverage p Hs S₀ (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ μ₀ f)
        ν) ν =
    kpSectionAverage p H' S₀ (hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ' μ₁
      (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (flatBorelFamily p f ν) ν) := by
  let a := σ (permGL K w)
  let ν' : Fin r → ℂ := fun i => ν (w⁻¹ i)
  let χν := kpStarFlatCharacter hT χ ν
  let χν' := kpStarFlatCharacter hT' χ' ν'
  let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  let hB' := hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  have hpa : p a = permGL (Adeles K) w := (U).map_permGL w
  have hχν' (h : Hs) (h' : H') (hh' : (h' : G) = a * h * a⁻¹) : χν' h' = χν h := by
    obtain ⟨t, ht⟩ := mem_borelTorusPreimage_iff.mp (hT' h'.2)
    have hph : p h = diagonalMatrixUnits (Adeles K) (t ∘ w) := calc
      p h = p (a⁻¹ * (h' : G) * a) := by congr 1; rw [hh']; group
      _ = _ := by
        rw [map_mul, map_mul, map_inv, hpa, ht, permGL_inv_mul_diagonalMatrixUnits_mul]
    apply Units.ext
    change (↑((χ' * borelTorusTwist hT' ν') h') : ℂ) = ↑((χ * borelTorusTwist hT ν) h)
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, Units.val_mul, Units.val_mul,
      hχ' h h' hh', borelTorusTwist_apply hT' ν' ht, borelTorusTwist_apply hT ν hph,
      borelHeightCharacter_comp_perm]
  let fν := flatBorelFamily p f ν
  let I := borelIntertwiningIntegral U μ w
  let Mν := kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w fν ν
  have hfν := flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν
  have hcomp := (hfact _ (IsKPEisensteinCharacter.twist D c hOpen hπ hσ hω ν)
    H hH hc hT χν (IsKPStarCharacter.twist D c hOpen hπ σ hσ hT hχ ν) μ₀ hμ₀ hμ₀inv).2.2.2.2.1
    _ (IsKPEisensteinExponent.twist D c hl ν) hν μ hμ w H' hH' hT' χν' hχν'
    μ₁ hμ₁ hμ₁inv fν hfν
  have hsrc := kpSectionAverage_flatBorelFamily (S := S₀) hT hB χ μ₀ f ν
  have htgt := kpSectionAverage_flatBorelFamily (S := S₀) hT' hB' χ' μ₁ Mν ν'
  change kpSectionAverage p Hs S₀ hB χν μ₀ fν = _ at hsrc
  change kpSectionAverage p H' S₀ hB' χν' μ₁ (flatBorelFamily p Mν ν') = _ at htgt
  have hI : I fν = flatBorelFamily p Mν ν' := by
    funext g
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    rw [isFlatBorelFamily_flatBorelFamily p Mν ν' g t ht]
    exact borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining
      D hOpen hπ hA σ hσ μ w fν ν ht
  funext g
  have hg := hcomp g
  change I (kpSectionAverage p Hs S₀ hB χν μ₀ fν) g =
    kpSectionAverage p H' S₀ hB' χν' μ₁ (I fν) g at hg
  rw [hsrc, hI, htgt] at hg
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  apply mul_left_cancel₀ (borelHeightCharacter_ne_zero ν' t)
  rw [← borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w _ ν ht,
    ← isFlatBorelFamily_flatBorelFamily p _ ν' g t ht]
  exact hg

end Intertwining

end Twist

end Langlands.KazhdanPatterson
