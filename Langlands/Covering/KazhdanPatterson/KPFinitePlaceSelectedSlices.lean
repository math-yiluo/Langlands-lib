import Langlands.Covering.KazhdanPatterson.KPFinitePlaceStarSlices
import Langlands.Covering.KazhdanPatterson.KPSelectedSliceSpan
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation

/-! # Principal-series vectors of finite selected slice spans -/
noncomputable section

set_option autoImplicit false
set_option hygiene false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter Function KTheory NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.KazhdanPatterson
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  (v : Langlands.Global.FinitePlace K)

set_option quotPrecheck false
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "Φ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "jᵥ" => kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (D₀).cocycle
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "Z" => kpPowerCenterPreimage D₀ c
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  {σ : RationalGL K r →* E} (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
  {ε : rootsOfUnity n K →* ℂˣ} (hε : Injective ε)
  {ω : Z →* ℂˣ} (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
  {H : ∀ q, Subgroup ((D₀).localCocycle q).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
  {hZ : Z ≤ kpAdelicLocalProduct D₀ H} {ξ : kpAdelicLocalProduct D₀ H →* ℂˣ}
  (hξ : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hZ ω ξ)
  (Dv : LocalSplitData (projection Cᵥ))
  (hDv : @IsHomeomorph _ _ _ Dv.topology Φ)

local notation "Hs" => kpAdelicLocalProduct D₀ H
local notation "hB" => (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1).trans
  (kpAdelicTorusPreimage_le_borelPreimage D₀)
local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v ε hε
local notation "I" => borelInducedFunctions p U Hs hB ξ

local notation "P" => kpFinitePlaceStarSliceCharacter hζ c hc ρ hJ s hs v hOpen hε hω hH hξ Dv hDv
local notation "V" => KTheory.NumberFieldPlace K
local notation "E₀" q:max => ((D₀).localCocycle q).Extension

include hcoeff in
/-- The finite selected slice span consists of scalar values of vectors of the finite
principal series, with the adelic central character transported to the place. -/
def KPFinitePlaceSelectedSlicesStatement : Prop :=
  letI : TopologicalSpace E := (D₀).adelicTopology
  (P).centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω ∧
  ∀ (F : E → ℂ), F ∈ I →
    ∀ (S : Finset V) (hv : Sum.inl v ∈ S) (φ : (∀ q : S, E₀ q.val) → ℂ)
      (T : ∀ q, E₀ q → ℂ),
      (∀ q ∉ S, T q 1 = 1) →
      (∀ z : (D₀).RestrictedLocalCovers,
        F ((D₀).coverMap z) =
          φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, T q.val (z q.val)) →
      ∀ ψ ∈ kpSelectedPlaceSliceSpan φ ⟨Sum.inl v, hv⟩,
        letI := Dv.topology
        ∃ f : ((P).principalSeries hn).obj, ∀ y, ψ y = (P).scalarValue hn f ((Φ) y)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 400000 in
theorem kpFinitePlaceSelectedSlices :
    KPFinitePlaceSelectedSlicesStatement hζ c hc ρ hJ s hs hcoeff v hOpen hπ hσ hε hω hH hξ Dv hDv := by
  let : TopologicalSpace E := (D₀).adelicTopology
  let : TopologicalSpace (Cᵥ).Extension := Dv.topology
  obtain ⟨hCenter, hRestriction⟩ :=
    kpFinitePlaceStarSlices hζ c hc ρ hJ s hs hcoeff v hOpen hπ hσ hε hω hH hξ Dv hDv
  refine ⟨hCenter, ?_⟩
  intro F hF S hv φ T hT hfactor ψ hψ
  let q : S := ⟨Sum.inl v, hv⟩
  let value : ((P).principalSeries hn).obj →ₗ[ℂ] (E₀ q.val → ℂ) :=
    LinearMap.pi fun y => (P).scalarValueLinear hn ((Φ) y)
  let d₀ : DecidableEq V := inferInstance
  let d₁ : DecidableEq V := Classical.decEq V
  let dec (d : DecidableEq V) : DecidableEq S := letI := d; inferInstance
  let span (d : DecidableEq S) := @kpSelectedPlaceSliceSpan S d (fun t => E₀ t.val) φ q
  let embed (d : DecidableEq V) := letI := d; (D₀).localEmbedding q.val
  have hrange : span (dec d₁) ≤ LinearMap.range value := by
    refine kpSelectedSliceSpan_le D₀ S q F φ T hT hfactor _ ?_
    intro z _
    obtain ⟨f, hf⟩ := hRestriction F hF ((D₀).coverMap z)
    refine ⟨f, funext fun y => ?_⟩
    change (P).scalarValue hn f ((Φ) y) = F (embed d₁ y * (D₀).coverMap z)
    rw [congrArg embed (Subsingleton.elim d₁ d₀), hf]
    change F (jᵥ ((Φ) y) * (D₀).coverMap z) = F (embed d₀ y * (D₀).coverMap z)
    rw [kpFinitePlaceAdelicEmbedding_apply, MulEquiv.symm_apply_apply]
  have hspan : span (dec d₁) = span (dec d₀) :=
    congrArg (span ∘ dec) (Subsingleton.elim d₁ d₀)
  have hvalue : ψ ∈ LinearMap.range value := (hspan ▸ hrange) hψ
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp hvalue
  refine ⟨f, fun y => ?_⟩
  exact congrFun hf.symm y

end Langlands.KazhdanPatterson.WeilHilbertSymbol
