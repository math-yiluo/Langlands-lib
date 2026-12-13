import Langlands.Covering.KazhdanPatterson.KPSelectedTensorSquare
import Langlands.Covering.KazhdanPatterson.KPStarSelectedInverses
import Langlands.Covering.KazhdanPatterson.KPSectionAverageFixedAdjacentEuler
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatAdjacentStarTensor

/-! # Selected tensor values of adjacent intertwiners on star averages -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson
open Filter _root_.MeasureTheory Set
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.SeveralComplex Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.AdelicCoordinateExhaustion
open Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open Function IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open scoped Classical RestrictedProduct
set_option synthInstance.maxSize 256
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
set_option quotPrecheck false in
local notation "E" => (D₀).cocycle.Extension
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (ε : rootsOfUnity n K →* ℂˣ)

local notation "Γ" => kpEisensteinSections D₀ c σ hOpen hπ hA hσ

local notation "P" S:arg => kpSelectedCoverPlaces S
set_option quotPrecheck false in
local notation "L" => (D₀).RestrictedLocalCovers
local notation "F" => Langlands.Global.FinitePlace K
set_option quotPrecheck false in
local notation "E₀" q:arg => ((D₀).localCocycle q).Extension
local notation "r" => (m + 1)
private local instance (t : F) : MeasurableSpace (FiniteCompletion K t) := borel _

local notation "S₀" => kpRationalPowerCenterSubgroup D₀ c σ
local notation "T" => kpAdelicTorusPreimage D₀
local notation "Z" => kpPowerCenterPreimage D₀ c
local notation "Hs" H:arg => kpAdelicLocalProduct D₀ H
local notation "Q" H:arg => kpStarQuotient D₀ c σ H
local notation "hB[" h "]" => le_trans h (kpAdelicTorusPreimage_le_borelPreimage D₀)
local notation "avg[" H "," h "," ξ "," m "]" => kpSectionAverage p (Hs H) S₀ hB[h] ξ m

private local instance : MeasurableSpace (Adeles K) := borel _

private abbrev gap (n : ℕ) {rank : ℕ} (i j : Fin rank) (ν : Fin rank → ℂ) : ℂ :=
  n * (ν i - ν j)

private abbrev strip (n : ℕ) {rank : ℕ} (l : Fin rank → ℝ) : Set (Fin rank → ℂ) :=
  {ν | ∀ k m : Fin rank, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

variable
  (μ : Measure (Adeles K)) (N : Equiv.Perm (Fin (m + 1)) → (E → ℂ) → E → ℂ)
  (ψ : UnitaryAdditiveCharacter (Adeles K))
  (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (μf : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2500000 in
/-- The selected tensor comparison on the full strip, with a fixed set of
places and a joint factor independent of the spectral parameter. -/
def KPStarSelectedTensorValueStatement : Prop :=
  letI := (D₀).adelicTopology
  Function.Injective ε → 2 ≤ r → IsCovolumeOneAdeleHaar μ →
  IsKPNormalizedIntertwiningFamily D₀ c hOpen hπ hA σ hσ ε μ N →
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  ∀ (ω ω' : Z →* ℂˣ) (l : Fin r → ℝ) (χ : Fin r → Fin r → HeckeCharacter K),
  IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
  (∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
  (∀ i j, i ≠ j → χ j i = (χ i j)⁻¹) →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  let w := Equiv.swap i j
  ∀ (H H' : ∀ v, Subgroup ((D₀).localCocycle v).Extension),
    IsKPLocalMaximalAbelianFamily D₀ H → IsKPLocalMaximalAbelianFamily D₀ H' →
    Hs H' = (Hs H).map (MulAut.conj (σ (GroupScheme.GeneralLinear.permGL K w))).toMonoidHom →
    ∀ (hcH : Z ≤ Hs H) (hcH' : Z ≤ Hs H') (hT : Hs H ≤ T) (hT' : Hs H' ≤ T)
      (ξ : Hs H →* ℂˣ) (ξ' : Hs H' →* ℂˣ),
      IsKPStarCharacter D₀ c σ (Hs H) hcH ω ξ → IsKPStarCharacter D₀ c σ (Hs H') hcH' ω' ξ' →
      (∀ (h : Hs H) (h' : Hs H'),
        (h' : E) = σ (GroupScheme.GeneralLinear.permGL K w) * h *
          (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ → ξ' h' = ξ h) →
      letI : MeasurableSpace (Q H) := borel _
      letI : MeasurableSpace (Q H') := borel _
      ∀ (m₀ : Measure (Q H)) (m' : Measure (Q H')),
        IsProbabilityMeasure m₀ → IsProbabilityMeasure m' →
        SMulInvariantMeasure (Hs H) (Q H) m₀ → SMulInvariantMeasure (Hs H') (Q H') m' →
        CompactSpace (Q H) → CompactSpace (Q H') →
      ∀ f ∈ Γ ω,
        (∀ ν ∈ strip n l, kpNormalizedFlatSection D₀ N w (flatBorelFamily p f) ν ∈ Γ ω') →
      ∀ (S : Finset (FinitePlace K)),
        (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
          (topologicalData v).multiplicativeConductor ((χ i j).finiteComponent v) = 0) →
      ∀ (dR dR' : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
        (dC dC' : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData),
        (∀ v, IsRealCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dR v)) →
        (∀ v, IsRealCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dR' v)) →
        (∀ v, IsComplexCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dC v)) →
        (∀ v, IsComplexCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dC' v)) →
      ∀ (μloc : ∀ q : S, Measure (FiniteCompletion K q.val)) [∀ q, (μloc q).IsAddHaarMeasure],
        (∀ q, μloc q (q.val.adicCompletionIntegers K) = 1) →
      (∀ q ∉ P S, KPSectionAverageTailConditions D₀ H ξ q) →
      (∀ q ∉ P S, ∀ k ∈ (D₀).liftedLevel q, ∀ g, f (g * (D₀).localEmbedding q k) = f g) →
      let av := avg[H, hT, ξ, m₀] f
      ∃ (φ : (∀ q : P S, E₀ q.val) → ℂ) (Φ : ∀ q, E₀ q → ℂ),
        (∀ q ∉ P S, ∀ y ∈ (D₀).liftedLevel q, Φ q y = 1) ∧
        (∀ z : L, av ((D₀).coverMap z) =
          φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ P S}, Φ q.val (z q.val)) ∧
        ∀ a : L, (D₀).coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
          (∀ q ∉ P S, a q ∈ (D₀).liftedLevel q) →
        ∀ ν ∈ strip n l, IsKPSelectedTensorValue D₀ hA S μloc i j a ((n : ℝ) * (l i - l j))
          (fun q z => kpSelectedRootDenominator (χ i j) dR dC z q.val) ν
          (kpSelectedHeckeEpsilon ψf μf aR aC (χ i j) S dR dC (gap n i j ν)) av Φ
          (avg[H', hT', ξ', m'] (kpNormalizedFlatSection D₀ N w (flatBorelFamily p f) ν))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3500 in
theorem kpStarSelectedTensorValue : KPStarSelectedTensorValueStatement
    hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μ N ψ ψf μf aR aC := by
  let : TopologicalSpace E := (D₀).adelicTopology
  intro hε hr hμ hN hdiag hψf hψR hψC ω ω' l χ hω hl hχ hχinv i j hij w H H' hH hH' hconj
    hcH hcH' hT hT' ξ ξ' hξ hξ' htransport
  let : MeasurableSpace (Q H) := borel _
  let : MeasurableSpace (Q H') := borel _
  intro m₀ m' hm hm' hmInv hm'Inv hQ hQ' f hf hsec
    S hS dR dR' dC dC' hdR hdR' hdC hdC' μloc hhaar hμloc htail hper av
  have hne : i ≠ j := by intro h; subst j; omega
  obtain ⟨B, hB⟩ := kpSectionAverageFixedAdjacentEuler hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε
    H hT hε hr hQ hH hcH ω ξ l hξ hω hl m₀ hm hmInv μ hμ i j hij (χ i j) (hχ i j hne)
  obtain ⟨φ, Φ, hΦ, hfac, hev⟩ := hB S htail f hf hper
  have hone : ∀ q ∉ P S, ∀ y ∈ (D₀).liftedLevel q, Φ q y = 1 := by
    intro q hq y hy
    simpa only [one_mul, (hΦ q hq).2.1] using (hΦ q hq).1 1 y hy
  refine ⟨φ, Φ, hone, hfac, ?_⟩
  intro a ha hlevel ν hν grid k e hexp G hG x hx
  have hFact := kpFactorizableSectionsStatement_holds K n hζ r c hc ρ J hJ s hs hcoeff hTor
    hOpen hπ ε hε
  exact IsKPNormalizedIntertwiningFamily.flatValue_kpSectionAverage_adjacent_tensor
    (D := D₀) (ω := ω) (ω' := ω') (l := l) (χ := χ) ψ ψf μf aR aC hN hμ
    hdiag hψf hψR hψC hFact hω hl hχ hχinv i j hij H H' hH hH' hconj
    hcH hcH' hT hT' ξ ξ' hξ hξ' htransport m₀ m' hm hm' hmInv hm'Inv hQ hQ' f hf hsec
    S hS dR dR' dC dC' hdR hdR' hdC hdC' μloc hμloc grid k e Φ (fun q hq => (hΦ q hq).2.1)
    hexp a G hG x B (hev a x ha hlevel hx) ν hν

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
