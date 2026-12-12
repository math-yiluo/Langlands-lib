import Langlands.Covering.KazhdanPatterson.KPSelectedArchimedeanEntire
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceStarEntire
import Langlands.Covering.KazhdanPatterson.KPFiniteSelectedLocalIntegral
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceAdelicSplitting
import Langlands.Covering.KazhdanPatterson.KPSectionAverageRegularity
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatInversionComparison

/-! # Local entire numerators of selected star slices -/

noncomputable section

open Function Filter MeasureTheory IsDedekindDomain
open NumberField hiding FinitePlace
open Langlands.Global hiding InfinitePlace
open Langlands.Global (FinitePlace)
open Langlands.GeneralLinear Langlands.KTheory
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open Langlands.Covering.GenuineAutomorphic Langlands.Archimedean HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean
open GlobalClassFieldTheory.Reciprocity
open scoped Classical NNReal RestrictedProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  finitePlaceLocalArtinCompletionValuativeRel finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u v

variable {K : Type u} [Field K] [NumberField K]

set_option hygiene false in
local notation "V" => KTheory.NumberFieldPlace K
set_option hygiene false in
local notation "F" q:max => placeCompletion K q

private local instance (q : V) : MeasurableSpace (F q) := borel _
private local instance (q : V) : BorelSpace (F q) := ⟨rfl⟩
private local instance (q : InfinitePlace K) : MeasurableSpace q.Completion := borel _

/-- The coordinate Haar measure in the completion underlying the covering group. -/
def kpSelectedCoverHaar (μ : ∀ v, Measure (FiniteCompletion K v)) :
    ∀ q : V, Measure (F q)
  | .inl v => kpFiniteSelectedHaar v (μ v)
  | .inr v => kpSelectedInfiniteHaar v

variable {r n : ℕ}

local notation "Par" => (Fin r → ℂ)
local notation "I(" w ")" => ↥(permutationInversions r w)

/-- The reciprocal local factor of one Hecke character at a cover place. -/
def kpSelectedRootDenominator (χ : HeckeCharacter K)
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (s : ℂ) : V → ℂ
  | .inl v => 1 - HeckeEulerProduct.coeff χ v s
  | .inr v => if h : v.IsReal then (dR ⟨v, h⟩).lFactor.denominator s
      else (dC ⟨v, InfinitePlace.not_isReal_iff_isComplex.mp h⟩).lFactor.denominator s

/-- Local test functions with integrable dominant-chamber slices and entire
regularized integrals form a submodule. -/
private def kpSelectedEntireSliceSubmodule {A : Type v} [CommGroup A] [NeZero n]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    (hA : ∀ a : A, a ^ n = 1) (w : Equiv.Perm (Fin r)) (a x : D.RestrictedLocalCovers)
    (q : V) (μ : Measure (F q)) (Ω : Set Par) (d : Par → ℂ) :
    Submodule ℂ ((D.localCocycle q).Extension → ℂ) where
  carrier := {f | ∃ H : Par → ℂ, Differentiable ℂ H ∧ ∀ ν ∈ Ω,
    let J := kpIntertwiningLocalFactor D hA ν w a x q f
    let μ₀ := Measure.pi fun _ : I(w⁻¹) => μ
    Integrable J μ₀ ∧ H ν = d ν * ∫ X, J X ∂μ₀}
  zero_mem' := by
    refine ⟨0, differentiable_const _, fun ν _ => ?_⟩
    have hJ : kpIntertwiningLocalFactor D hA ν w a x q 0 = 0 := by
      funext X
      simp [kpIntertwiningLocalFactor]
    rw [hJ]
    simp
  add_mem' := by
    rintro f g ⟨H, hH, hf⟩ ⟨G, hG, hg⟩
    refine ⟨H + G, hH.add hG, fun ν hν => ?_⟩
    let J := kpIntertwiningLocalFactor D hA ν w a x q
    have hJ : J (f + g) = J f + J g := funext fun _ => mul_add _ _ _
    change Integrable (J (f + g)) _ ∧ H ν + G ν = d ν * ∫ X, J (f + g) X ∂_
    obtain ⟨hf₁, hf₂⟩ := hf ν hν
    obtain ⟨hg₁, hg₂⟩ := hg ν hν
    change H ν = d ν * ∫ X, J f X ∂_ at hf₂
    change G ν = d ν * ∫ X, J g X ∂_ at hg₂
    rw [hJ]
    refine ⟨hf₁.add hg₁, ?_⟩
    change H ν + G ν = d ν * ∫ X, (J f X + J g X) ∂_
    rw [integral_add hf₁ hg₁, hf₂, hg₂, mul_add]
  smul_mem' := by
    rintro b f ⟨H, hH, hf⟩
    refine ⟨fun ν => b * H ν, hH.const_mul b, fun ν hν => ?_⟩
    let J := kpIntertwiningLocalFactor D hA ν w a x q
    have hJ : J (b • f) = fun X => b * J f X := funext fun _ => mul_left_comm _ _ _
    change Integrable (J (b • f)) _ ∧ b * H ν = d ν * ∫ X, J (b • f) X ∂_
    obtain ⟨hf₁, hf₂⟩ := hf ν hν
    change H ν = d ν * ∫ X, J f X ∂_ at hf₂
    rw [hJ, integral_const_mul, hf₂, mul_left_comm b]
    exact ⟨hf₁.const_mul b, rfl⟩

namespace WeilHilbertSymbol

variable {m : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : V, (typeASteinbergProjection (m + 1) (F q)).ker ≤
    Subgroup.center (TypeASteinbergGroup (m + 1) (F q)))
  (ρ : ∀ q : V, (typeASteinbergProjection (m + 1) (F q)).ker →* rootsOfUnity n K)
  {J : ∀ q : V, Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (F q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : V, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : V) (α : TypeARoot ((m + 1) + 1)) (a b : (F q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)

set_option hygiene false in
local notation "D" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
set_option hygiene false in
local notation "E" q:max => ((D).localCocycle q).Extension
set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D
set_option hygiene false in
local notation "G" => (D).cocycle.Extension
set_option hygiene false in
local notation "r₀" => (m + 1)
set_option hygiene false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

variable [∀ q, TopologicalSpace (E q)] [∀ q, IsTopologicalGroup (E q)]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D).liftedLevel q : Set (E q)))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D).localCocycle q)))
  {σ : RationalGL K r₀ →* G} (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r₀ γ)
  {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
  (H : ∀ q, Subgroup (E q)) (hH : IsKPLocalMaximalAbelianFamily D H)

set_option hygiene false in
local notation "Q" => kpStarQuotient D c σ H
set_option hygiene false in
local notation "Hs" => kpAdelicLocalProduct D H
set_option hygiene false in
local notation "M" => kpPowerCenterPreimage D c
set_option hygiene false in
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
set_option hygiene false in
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ

private local instance : TopologicalSpace G := (D).adelicTopology
private local instance : MeasurableSpace Q := borel _

variable {ω : M →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω)
  {l : Fin r₀ → ℝ} (hl : IsKPEisensteinExponent D c ω l)
  (χ : Fin r₀ → Fin r₀ → HeckeCharacter K)
  (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hcH : M ≤ Hs) (hT : Hs ≤ kpAdelicTorusPreimage D) {χStar : Hs →* ℂˣ}
  (hStar : IsKPStarCharacter D c σ Hs hcH ω χStar)
  [CompactSpace Q] (μ : Measure Q) [IsFiniteMeasure μ] [SMulInvariantMeasure Hs Q μ]
  {f : G → ℂ} (hf : f ∈ Γ ω) (hK : IsInfiniteCompactFinite p f)

set_option hygiene false in
local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
set_option hygiene false in
local notation "ψ" => kpSectionAverage p Hs (kpRationalPowerCenterSubgroup D c σ) hB χStar μ f

include hcoeff hOpen hπ hσ hε hH hω hl hχ hcH hStar hf hK in
set_option maxHeartbeats 3200000 in
/-- The selected one-place slice spans inherit the finite or archimedean entire
continuation with the corresponding reciprocal factors. -/
theorem kpSelectedStarSliceEntire
    (w : Equiv.Perm (Fin r₀)) (a x : (D).RestrictedLocalCovers)
    (ha : p ((D).coverMap a) = (AdelicGL.rational K r₀ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    {S : Finset V} (φ : (∀ q : S, E q.val) → ℂ) (Φ : ∀ q, E q → ℂ)
    (hΦ : ∀ q ∉ S, Φ q 1 = 1)
    (hψ : ∀ z : (D).RestrictedLocalCovers, ψ ((D).coverMap z) =
      φ (fun t => z t.val) * ∏ᶠ t : {t // t ∉ S}, Φ t.val (z t.val))
    (μfin : ∀ v, Measure (FiniteCompletion K v)) [∀ v, (μfin v).IsAddHaarMeasure]
    (dR : ↥(permutationInversions r₀ w) → {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : ↥(permutationInversions r₀ w) → {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (hdR : ∀ i v, IsRealCharacterPresentation v.property
      ((χ i.val.1 i.val.2).infiniteComponent v.val) (dR i v))
    (hdC : ∀ i v, IsComplexCharacterPresentation v.property
      ((χ i.val.1 i.val.2).infiniteComponent v.val) (dC i v))
    (q : S) (g : E q.val → ℂ) (hg : g ∈ kpSelectedPlaceSliceSpan φ q) :
    ∃ H : (Fin r₀ → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ ν ∈ kpEisensteinConvergenceSet l,
      let J := kpIntertwiningLocalFactor D hA ν w a x q.val g
      let μ₀ := Measure.pi fun _ : ↥(permutationInversions r₀ w⁻¹) => kpSelectedCoverHaar μfin q.val
      Integrable J μ₀ ∧ H ν =
        (∏ i : ↥(permutationInversions r₀ w), kpSelectedRootDenominator (χ i.val.1 i.val.2)
          (dR i) (dC i) ((n : ℂ) * (ν i.val.1 - ν i.val.2)) q.val) * ∫ X, J X ∂μ₀ := by
  let R := ↥(permutationInversions r₀ w)
  let d (q : V) (ν : Fin r₀ → ℂ) := ∏ i : R, kpSelectedRootDenominator (χ i.val.1 i.val.2)
    (dR i) (dC i) ((n : ℂ) * (ν i.val.1 - ν i.val.2)) q
  let N (q : V) := kpSelectedEntireSliceSubmodule D hA w a x q (kpSelectedCoverHaar μfin q)
    (kpEisensteinConvergenceSet l) (d q)
  change g ∈ N q.val
  apply (show kpSelectedPlaceSliceSpan φ q ≤ N q.val from Submodule.span_le.mpr ?_) hg
  rintro _ ⟨y, rfl⟩
  let := (D).adelic_isTopologicalGroup hOpen
  obtain ⟨hcont, hsmooth, hlevel, hcompact, hind⟩ :=
    kpSectionAverage_regularity D c hOpen hπ hA σ hσ H hH hcH hT χStar hStar μ hf hK
  have hdom (ν : Fin r₀ → ℂ) (hν : ν ∈ kpEisensteinConvergenceSet l) (i j : Fin r₀)
      (hij : i < j) : l j + (ν j).re < l i + (ν i).re := by
    linarith [IsKPEisensteinDominant.one_lt_sub hν hij]
  have hilt (i : R) : i.val.1 < i.val.2 :=
    ((mem_permutationInversions_iff r₀ w _).mp i.property).1
  rcases q with ⟨q, hq⟩
  rcases q with v | v
  · let e := kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
    have he : projection (kpFinitePlaceLocalCocycle hζ v c hc ρ)
        ((e (a (.inl v)))⁻¹) = permutation r₀ (F (.inl v)) w := by
      rw [map_inv]
      change (e (a (.inl v))).right⁻¹ = _
      rw [kpFinitePlaceCoverEquiv_right, kpSelectedWeylLift_projection D w a ha, inv_inv]
    have hlaw := isBorelInducedLaw_kpSectionAverage D c hOpen hπ hA σ hσ H hT χStar μ hH hStar hf
    have hsli := kpSelectedFiniteSlice_mem_induced D φ hΦ hψ hOpen hπ hA σ hσ H hB χStar
      hlevel hlaw v hq y
    let μv := kpSelectedCoverHaar μfin (.inl v)
    have hμv := kpFiniteSelectedHaar_isAddHaarMeasure v (μfin v)
    obtain ⟨H₀, hH₀, hval⟩ := kpFinitePlaceStarIntertwiningEntire hζ c hc ρ hJ s hs
      hcoeff v hOpen (hπ _) H hH hε hω hl χ hχ hcH hB hStar μv hμv w a x he hsli
    refine ⟨H₀, hH₀, fun ν hν => ?_⟩
    have h := hval ν (fun i hi => hdom ν hν i.1 i.2 (hilt ⟨i, hi⟩))
    change Integrable _ _ ∧ H₀ ν = d (.inl v) ν * _
    have hd := Finset.prod_attach (permutationInversions r₀ w) (fun i =>
      1 - HeckeEulerProduct.coeff (χ i.1 i.2) v ((n : ℂ) * (ν i.1 - ν i.2)))
    change d (.inl v) ν = _ at hd
    rw [hd]
    exact h
  · have hp := kpNumberFieldAdelicProjection_isCoveringMap D hOpen hπ
    by_cases hv : v.IsReal
    · let P := ArchimedeanPlaceModel.ofIsReal hv
      let g := (D).localEmbedding (.inr v) (x (.inr v)) * kpSelectedSliceBase D ⟨.inr v, hq⟩ y
      let b := kpArchimedeanLocalEmbedding D P (a (.inr v))
      have hb := kpArchimedeanLocalEmbedding_WeylLift D P w a ha
      obtain ⟨H₀, hH₀, hval⟩ := kpRealCoveredIntertwiningEntire hv χ D c U hA hζ hp hl hχ
        hcont hsmooth hcompact hind g w b hb
      have h := kpSelectedArchimedeanSliceEntire D hA P (volume : Measure ℝ) w a x hq
        φ y hΦ hψ (kpEisensteinConvergenceSet l) (d (.inr v)) H₀ hH₀ (by
          intro ν hν
          let J := kpCoveredLocalIntertwiningIntegrand (kpSelectedArchimedeanUpperLift D P hA)
            (P.coveredFactor p).subtype w b (flatBorelFamily p ψ ν) g
          let μ₀ := Measure.pi fun _ : InversionRoot w => (volume : Measure ℝ)
          have hr := hval ν (hdom ν hν)
          change Integrable J μ₀ ∧ H₀ ν = kpRealCoveredWeylDenominator (n := n) hv χ w ν *
            ∫ X, J X ∂μ₀ at hr
          change Integrable J μ₀ ∧ H₀ ν = d (.inr v) ν * ∫ X, J X ∂μ₀
          simpa only [d, kpSelectedRootDenominator, dite_eq_left hv,
            kpSelectedRealDenominator (n := n) hv χ w (fun i => dR i ⟨v, hv⟩)
              (fun i => hdR i ⟨v, hv⟩)] using hr)
      have hm : kpSelectedCoverHaar μfin (.inr v) = (volume : Measure ℝ).map P.ringEquiv.symm := by
        change kpSelectedInfiniteHaar v = _
        rw [kpSelectedInfiniteHaar, dite_eq_left hv]
        rfl
      change _ ∈ kpSelectedEntireSliceSubmodule D hA w a x (.inr v)
        (kpSelectedCoverHaar μfin (.inr v)) (kpEisensteinConvergenceSet l) (d (.inr v))
      rw [hm]
      exact h
    · let hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
      let P := ArchimedeanPlaceModel.ofIsComplex hv'
      let g := (D).localEmbedding (.inr v) (x (.inr v)) * kpSelectedSliceBase D ⟨.inr v, hq⟩ y
      let b := kpArchimedeanLocalEmbedding D P (a (.inr v))
      have hb := kpArchimedeanLocalEmbedding_WeylLift D P w a ha
      obtain ⟨j, hj, hjp⟩ := kpComplexPlaceAdelicSplitting hζ c hc ρ hJ s hs hv'
        (hcoeff (.inr v)) hp.isLocalHomeomorph
      obtain ⟨H₀, hH₀, hval⟩ := kpSelectedComplexCoveredEntire D hA c hv' U ω
        hω.1 j hj hjp w b hb hl (fun i => χ i.val.1 i.val.2) (fun i => hχ _ _ (hilt i))
        (fun i => dC i ⟨v, hv'⟩) (fun i => hdC i ⟨v, hv'⟩) ψ hsmooth hind hcompact g
      let : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
      have h := kpSelectedArchimedeanSliceEntire D hA P complexStandardMeasure.measure w a x hq
        φ y hΦ hψ (kpEisensteinConvergenceSet l) (d (.inr v)) H₀ hH₀ (by
          intro ν hν
          let J := kpCoveredLocalIntertwiningIntegrand (kpSelectedArchimedeanUpperLift D P hA)
            (P.coveredFactor p).subtype w b (flatBorelFamily p ψ ν) g
          let μ₀ := Measure.pi fun _ : InversionRoot w => complexStandardMeasure.measure
          have hcν := hval ν (fun i => hdom ν hν i.val.1 i.val.2 (hilt i))
          change Integrable J μ₀ ∧ H₀ ν = _ * ∫ X, J X ∂μ₀ at hcν
          change Integrable J μ₀ ∧ H₀ ν = d (.inr v) ν * ∫ X, J X ∂μ₀
          simpa only [d, kpSelectedRootDenominator, dite_eq_right hv] using hcν)
      have hm : kpSelectedCoverHaar μfin (.inr v) = complexStandardMeasure.measure.map
          P.ringEquiv.symm := by
        change kpSelectedInfiniteHaar v = _
        rw [kpSelectedInfiniteHaar, dite_eq_right hv]
        rfl
      change _ ∈ kpSelectedEntireSliceSubmodule D hA w a x (.inr v)
        (kpSelectedCoverHaar μfin (.inr v)) (kpEisensteinConvergenceSet l) (d (.inr v))
      rw [hm]
      exact h

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
