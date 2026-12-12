import Langlands.Covering.KazhdanPatterson.KPSectionAverageFixedEuler
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedIntegral
import Langlands.Covering.KazhdanPatterson.KPAdelicPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Euler factorization of a fixed adjacent star average -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson


open Filter Function _root_.MeasureTheory NumberField IsDedekindDomain KTheory
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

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

variable (H : ∀ q : KTheory.NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
variable (hT : kpAdelicLocalProduct D₀ H ≤ kpAdelicTorusPreimage D₀)

local notation "Hs" => kpAdelicLocalProduct D₀ H
local notation "Q" => kpStarQuotient D₀ c σ H
local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)
local notation "rootHecke[" h "]" =>
  kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε _ h

local notation "P" S:arg => kpSelectedCoverPlaces S
set_option quotPrecheck false in
local notation "L" => (D₀).RestrictedLocalCovers
local notation "F" => Langlands.Global.FinitePlace K
set_option quotPrecheck false in
local notation "E₀" q:arg => ((D₀).localCocycle q).Extension

private theorem finitePlacesOf_kpSelectedCoverPlaces (S : Finset F) :
    finitePlacesOf (P S) = S := by
  ext v
  exact mem_finitePlacesOf.trans Finset.inl_mem_disjSum

set_option maxHeartbeats 3000000 in
/-- At any admissible fixed set of places, the complementary Euler factor of an
adjacent star intertwining integral is the partial Hecke quotient of its simple
root character. -/
def KPSectionAverageFixedAdjacentEulerStatement : Prop :=
  letI := (D₀).adelicTopology
  letI : MeasurableSpace Q := borel _
  letI : MeasurableSpace (Adeles K) := borel _
  Function.Injective ε → 2 ≤ m + 1 → CompactSpace Q →
  IsKPLocalMaximalAbelianFamily D₀ H →
  ∀ (hcH : kpPowerCenterPreimage D₀ c ≤ Hs)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (ξ : Hs →* ℂˣ) (l : Fin (m + 1) → ℝ),
    IsKPStarCharacter D₀ c σ Hs hcH ω ξ →
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    ∀ (μ : Measure Q), IsProbabilityMeasure μ → SMulInvariantMeasure Hs Q μ →
    ∀ (μA : Measure (Adeles K)), IsCovolumeOneAdeleHaar μA →
    ∀ (i j : Fin (m + 1)), j.val = i.val + 1 →
      ∀ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D₀ c ω i j χ →
      let w := Equiv.swap i j
      ∃ B : ℝ, ∀ (S : Finset F),
        (∀ q ∉ P S, KPSectionAverageTailConditions D₀ H ξ q) →
        ∀ f ∈ Γ ω,
          (∀ q ∉ P S, ∀ k ∈ (D₀).liftedLevel q, ∀ g, f (g * (D₀).localEmbedding q k) = f g) →
          let av := kpSectionAverage p Hs (kpRationalPowerCenterSubgroup D₀ c σ) hB ξ μ f
          ∃ (φ : (∀ q : P S, E₀ q.val) → ℂ) (Φ : ∀ q, E₀ q → ℂ),
            (∀ q ∉ P S, IsKPNormalizedSphericalVector D₀ hOpen hπ hA σ hσ H hB ξ q (Φ q)) ∧
            (∀ z : L, av ((D₀).coverMap z) =
              φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ P S}, Φ q.val (z q.val)) ∧
            ∀ (a x : L),
              (D₀).coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
              (∀ q ∉ P S, a q ∈ (D₀).liftedLevel q) →
              (∀ q ∉ P S, x q ∈ (D₀).liftedLevel q) →
              ∀ ν ∈ kpEisensteinConvergenceSet l, B < (n * (ν i - ν j)).re →
                borelIntertwiningIntegral U μA w (flatBorelFamily p av ν) ((D₀).coverMap x) =
                  kpPartialSphericalFactor χ S (n * (ν i - ν j)) *
                    ∫ y in integralOutside I(w⁻¹) S,
                      kpIntertwiningSelectedFactor D₀ hA (P S) av ν w a x y
                        ∂(Measure.pi fun _ : I(w⁻¹) => μA)

set_option maxHeartbeats 3000000 in
theorem kpSectionAverageFixedAdjacentEuler :
    KPSectionAverageFixedAdjacentEulerStatement hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε H hT := by
  let : TopologicalSpace E := (D₀).adelicTopology
  let : MeasurableSpace Q := borel _
  let : MeasurableSpace (Adeles K) := borel _
  intro hε hr hcomp hH hcH ω ξ l hξ hω hl μ hμ hμinv μA hμA i j hij χ hχ w
  have hInv : I(w) = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  have hij' : i ≠ j := by intro h; subst j; omega
  have hχ' : rootHecke[hω] hij' = χ := by
    apply HeckeCharacter.ext_onIdeles
    intro x
    rw [hχ.onIdeles_eq D₀ c hA x, kpAdelicPowerLiftComparison hζ c hc ρ hJ s hs hcoeff hij' x]
    rfl
  obtain ⟨B, hfixed⟩ := kpSectionAverageFixedEuler hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε H hT
    hε hr hcomp hH hcH ω ξ l hξ hω hl μ hμ hμinv μA hμA w
  refine ⟨B, fun S hS f hf hright => ?_⟩
  obtain ⟨φ, Φ, hΦ, hφ, htail⟩ := hfixed (P S) hS f hf hright
  refine ⟨φ, Φ, hΦ, hφ, fun a x ha haL hxL ν hν hgap => ?_⟩
  have hg (k : Fin (m + 1) × Fin (m + 1)) (hk : k ∈ I(w)) :
      B < (n * (ν k.1 - ν k.2)).re := by
    rw [hInv, Finset.mem_singleton] at hk
    simpa [hk] using hgap
  obtain ⟨-, htail⟩ := htail a x ha haL hxL ν hν hg
  let t : I(w) := ⟨(i, j), hInv.symm ▸ Finset.mem_singleton_self _⟩
  let : Unique I(w) :=
    ⟨⟨t⟩, fun k => Subtype.ext (Finset.mem_singleton.mp (hInv ▸ k.property))⟩
  simpa only [finitePlacesOf_kpSelectedCoverPlaces, Fintype.prod_unique,
    show (default : I(w)).val = (i, j) from rfl, hχ'] using htail

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
