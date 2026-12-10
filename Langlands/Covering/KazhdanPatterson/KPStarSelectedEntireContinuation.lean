import Langlands.Covering.KazhdanPatterson.KPSectionAverageEulerFactorization
import Langlands.Covering.KazhdanPatterson.KPUniformSphericalContinuation

/-! # Entire regularization of selected-place intertwining integrals -/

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

/-- Reciprocal local factors regularize the selected-place integral of a
compact-finite flat star average on the full parameter space. -/
def KPStarSelectedEntireContinuationStatement (μA : AdeleMeasure) : Prop :=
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
        ∀ (w : W) (f : E → ℂ), f ∈ Γ ω →
          IsInfiniteCompactFinite p f → ∀ (a x : (D₀).RestrictedLocalCovers),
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
            HasKPSelectedSphericalEntireContinuation n l w χ (finitePlacesOf S) (fun ν =>
              ∫ y in integralOutside I(w⁻¹) (finitePlacesOf S),
                kpIntertwiningSelectedFactor D₀ hA S ψ ν w a x y
                  ∂(Measure.pi fun _ : I(w⁻¹) => μA))

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
