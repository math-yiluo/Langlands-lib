import Langlands.Covering.KazhdanPatterson.KPAdelicPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPSelectedSphericalContinuation
import Langlands.Covering.KazhdanPatterson.KPSectionAverageEulerFactorization
import Langlands.Covering.KazhdanPatterson.KPStarLongIntertwiningHolomorphy

/-! # Selected-place continuation for flat star averages -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory NumberField KTheory
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical NNReal RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection (m + 1) K))

set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "σ" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "hσ" => kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "V" => KTheory.NumberFieldPlace K
set_option quotPrecheck false in
local notation "E" => (D₀).cocycle.Extension
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "I(" w ")" => permutationInversions (m + 1) w
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (ε : rootsOfUnity n K →* ℂˣ)

local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
local notation "Γ" => kpEisensteinSections D₀ c σ hOpen hπ hA hσ

local notation "P" => kpPowerCenterPreimage D₀ c
local notation "AdeleMeasure" => @Measure (Adeles K) (borel (Adeles K))

private theorem inversion_lt {w : W} (i : I(w)) : i.val.1 < i.val.2 :=
  ((mem_permutationInversions_iff (m + 1) w i.val).mp i.property).1

/-- The selected integral for a star average has a holomorphic value after multiplication by the
reciprocal local L-factors. The selected set can be required to contain a prescribed finite set. -/
def KPStarSelectedPlaceContinuationStatement (μA : AdeleMeasure) : Prop :=
  letI := (D₀).adelicTopology
  letI : MeasurableSpace (Adeles K) := borel _
  ∀ (ω : P →* ℂˣ) (l : Fin (m + 1) → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    ∀ χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K,
      (∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ (H : ∀ q, Subgroup ((D₀).localCocycle q).Extension),
      IsKPLocalMaximalAbelianFamily D₀ H →
      let Hs := kpAdelicLocalProduct D₀ H
      let Q := kpStarQuotient D₀ c σ H
      letI : MeasurableSpace Q := borel _
      CompactSpace Q →
      ∀ (hcH : P ≤ Hs) (hT : Hs ≤ kpAdelicTorusPreimage D₀) (χStar : Hs →* ℂˣ),
        IsKPStarCharacter D₀ c σ Hs hcH ω χStar →
        ∀ (μ : Measure Q), IsProbabilityMeasure μ → SMulInvariantMeasure Hs Q μ →
        ∀ (w : W) (f : E → ℂ), f ∈ Γ ω → ∀ (a x : (D₀).RestrictedLocalCovers),
          (D₀).coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
          let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)
          let ψ := kpSectionAverage p Hs (kpRationalPowerCenterSubgroup D₀ c σ) hB χStar μ f
          ∃ S₀ : Finset V, ∀ S : Finset V, S₀ ⊆ S →
            (∀ q ∉ S, q ∈ kpNumberFieldTamePlaces n) →
            (∀ q ∉ S, a q ∈ (D₀).liftedLevel q) →
            (∀ q ∉ S, x q ∈ (D₀).liftedLevel q) →
            (∃ (φ : (∀ q : S, ((D₀).localCocycle q.val).Extension) → ℂ)
              (Φ : ∀ q, ((D₀).localCocycle q).Extension → ℂ),
              (∀ q ∉ S, IsKPNormalizedSphericalVector D₀ hOpen hπ hA σ hσ H hB χStar q (Φ q)) ∧
              ∀ z : (D₀).RestrictedLocalCovers,
                ψ ((D₀).coverMap z) = φ (fun q => z q.val) *
                  ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val)) →
            HasKPSelectedSphericalContinuation n l w χ (finitePlacesOf S) (fun ν =>
              ∫ y in integralOutside I(w⁻¹) (finitePlacesOf S),
                kpIntertwiningSelectedFactor D₀ hA S ψ ν w a x y
                  ∂(Measure.pi fun _ : I(w⁻¹) => μA))

set_option maxHeartbeats 2500000 in
/-- The selected-place continuation criterion implies normalized scalar continuation for star
averages, by Euler factorization and holomorphy of the ordinary integral on its chamber. -/
theorem kpNormalizedFlatStarIntertwining_of_selectedPlaces {μA : AdeleMeasure}
    (hμA : IsCovolumeOneAdeleHaar μA) (hε : Injective ε) (hr : 2 ≤ m + 1)
    (hSel : KPStarSelectedPlaceContinuationStatement hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA) :
    KPNormalizedFlatStarIntertwiningProperties D₀ c hOpen hπ hA σ hσ ε μA := by
  let D := D₀
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel _
  intro ω l hω hl χ hχ Λ Λ' hΛ hΛ' H hH Hs Q hcomp hcH hT χStar hχStar μ hμ hμinv w f hf g ψ
  let := hμ
  have hfinite : IsFiniteMeasure μ := inferInstance
  obtain ⟨a, ha⟩ := D.coverMap_surjective ((σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
  obtain ⟨x, rfl⟩ := D.coverMap_surjective g
  let g := D.coverMap x
  obtain ⟨S₀, hS₀⟩ := hSel ω l hω hl χ hχ H hH hcomp hcH hT χStar hχStar
    μ hμ hμinv w f hf a x ha
  obtain ⟨B, hB⟩ := kpSectionAverageEulerFactorization hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ
    ε H hT hε hr hcomp hH hcH ω χStar l hχStar hω hl μ hμ hμinv μA hμA w
  obtain ⟨S, hsub, htame, haL, hxL, hφ, hfactor⟩ := hB f hf a x ha S₀
  let Jsel (ν : Fin (m + 1) → ℂ) : ℂ :=
    ∫ y in integralOutside I(w⁻¹) (finitePlacesOf S),
      kpIntertwiningSelectedFactor D hA S ψ ν w a x y ∂(Measure.pi fun _ : I(w⁻¹) => μA)
  let F (ν : Fin (m + 1) → ℂ) : ℂ := borelIntertwiningIntegral U μA w (flatBorelFamily p ψ ν) g
  have hχnorm i j (hij : i < j) := (hχ i j hij).norm_onIdeles hl hij.ne
  have hroot (i : I(w)) :
      kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω
        (inversion_lt i).ne = χ i.val.1 i.val.2 := by
    apply HeckeCharacter.ext_onIdeles
    intro t
    rw [(hχ _ _ (inversion_lt i)).onIdeles_eq D c hA,
      kpAdelicPowerLiftComparison hζ c hc ρ hJ s hs hcoeff (inversion_lt i).ne t]
    rfl
  have hint : kpEisensteinConvergenceSet l ⊆ kpFlatIntertwiningAbsoluteConvergenceSet
      D hOpen hπ hA σ hσ μA ψ w g := fun ν hν =>
    kpSectionAverageFlatIntertwining D c hOpen hπ hA σ hσ H hT ε
      hcomp hH hcH ω χStar l hχStar hω hl μ hfinite μA hμA f hf ν hν w g
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have hheight : Differentiable ℂ (fun ν : Fin (m + 1) → ℂ =>
      borelHeightCharacter (fun i => ν (w⁻¹ i)) t) :=
    (differentiable_borelHeightCharacter t).comp
      (differentiable_pi.2 fun i => differentiable_apply (w⁻¹ i))
  have hF : DifferentiableOn ℂ F (kpEisensteinConvergenceSet l) := by
    refine (hheight.differentiableOn.mul
      (differentiableOn_kpNormalizedIntertwining_flatBorelFamily_of_integrable D hOpen hπ
        hA σ hσ μA ψ w g hint)).congr fun ν _ => ?_
    exact borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ
      μA w (flatBorelFamily p ψ ν) ν ht
  refine kpNormalizedFlatContinuation_of_selectedPlaces n l w hχnorm hΛ hΛ' (B := B)
    (S := finitePlacesOf S) (Jsel := Jsel) hF ?_ (hS₀ S hsub htame haL hxL hφ)
  intro ν hν hgap
  simpa only [hroot] using (hfactor ν hν fun i hi => hgap ⟨i, hi⟩).2

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
