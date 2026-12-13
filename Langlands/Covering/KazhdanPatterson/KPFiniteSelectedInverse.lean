import Langlands.Covering.KazhdanPatterson.KPArchimedeanSelectedInverse
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSelectedSlices
import Langlands.Covering.KazhdanPatterson.KPFiniteSelectedContinuationPair
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology

/-! # Selected finite inverses for the Weil cover -/
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField hiding FinitePlace
open Langlands.Global hiding NumberFieldPlace
open IsDedekindDomain KTheory ValuativeRel _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeEulerProduct
open GeneralLinear (permutation)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K, (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker
    →* rootsOfUnity n K)
  (hcoeff : ∀ (q : NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : FinitePlace K)

set_option hygiene false
set_option quotPrecheck false

local notation "Fᵥ" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "Zᵥ" => kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v
local notation "L" => (D₀).RestrictedLocalCovers
open Filter Function
open scoped Classical RestrictedProduct
private local instance (t : FinitePlace K) : MeasurableSpace (FiniteCompletion K t) := borel _
local notation "r" => (m + 1)
local notation "v₀" => (Sum.inl v : NumberFieldPlace K)
local notation "liftAt" b:arg => kpFiniteSelectedWeylLift hζ c hc ρ hJ s hs v b
local notation "E" => NormalizedTwoCocycle.Extension (D₀).cocycle
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "Z" => kpPowerCenterPreimage D₀ c
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))
local notation "V" => KTheory.NumberFieldPlace K
local notation "E₀" q:max => ((D₀).localCocycle q).Extension

variable (i : Fin m)
local notation "w" => simpleSwap i

private theorem selectedLift_projection (a : L)
    (ha : p ((D₀).coverMap a) = (permutation r (Adeles K) w)⁻¹) :
    projection Cᵥ (liftAt a) = permutation r Fᵥ w := by
  rw [kpFiniteSelectedWeylLift, map_inv]
  have he : projection Cᵥ (eᵥ (a v₀)) = (permutation r Fᵥ w)⁻¹ :=
    (kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs _).trans
      (kpSelectedRepresentative_projection D₀ a ha v₀)
  rw [he, inv_inv]

private theorem selectedTwist_center (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) (ω ω' : Z →* ℂˣ)
    (hconj : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω')
    {g : (Cᵥ).Extension} (hg : projection Cᵥ g = permutation r Fᵥ w) :
    kpWeylTwist Cᵥ hg (Zᵥ ω) = Zᵥ ω' := by
  apply MonoidHom.ext
  intro z
  have hz := (kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v z).property
  exact (kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding hζ c hc ρ hJ s hs v
    σ hσ ω ω' hconj (Zᵥ ω) (fun _ _ => rfl) hg z hz).symm

/-- The selected finite inverse on the slice span of a star-induced section with
normalized tails, for the inducing character and its Weyl conjugate. -/
def KPFiniteSelectedInverseStatement : Prop :=
  (∀ (q : V) (α : TypeARoot (r + 1)) (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹) →
  ∀ [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  {σ : RationalGL K r →* E} (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
  {ε : rootsOfUnity n K →* ℂˣ} (_hε : Injective ε)
  {ω : Z →* ℂˣ} (_hω : IsKPEisensteinCharacter D₀ c σ ε ω)
  {H : ∀ q, Subgroup ((D₀).localCocycle q).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
  {hZ : Z ≤ kpAdelicLocalProduct D₀ H} {ξ : kpAdelicLocalProduct D₀ H →* ℂˣ}
  (_hξ : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hZ ω ξ),
  letI : TopologicalSpace E := (D₀).adelicTopology
  ∀ (ω' : Z →* ℂˣ), IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω' →
  ∀ (l : Fin r → ℝ), IsKPEisensteinExponent D₀ c ω l →
  ∀ (χ : HeckeCharacter K), IsKPRootPowerHeckeCharacter D₀ c ω i.castSucc i.succ χ →
    IsKPRootPowerHeckeCharacter D₀ c ω' i.castSucc i.succ χ⁻¹ →
  ∀ (S : Finset (FinitePlace K)) (hv : v ∈ S)
    (μ : ∀ t : S, Measure (FiniteCompletion K t.val)) [∀ t, (μ t).IsAddHaarMeasure],
    μ ⟨v, hv⟩ (v.adicCompletionIntegers K) = 1 →
  ∀ (a : L), p ((D₀).coverMap a) = (permutation r (Adeles K) w)⁻¹ →
    let T := kpSelectedCoverPlaces S
    let q := kpSelectedFiniteCoverPlace (S := S) ⟨v, hv⟩
    ∀ (F : E → ℂ), F ∈ borelInducedFunctions p
      (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) (kpAdelicLocalProduct D₀ H)
      ((kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1).trans
        (kpAdelicTorusPreimage_le_borelPreimage D₀)) ξ →
    ∀ (φ : (∀ t : T, E₀ t.val) → ℂ) (Φ : ∀ t, E₀ t → ℂ),
      (∀ t ∉ T, Φ t 1 = 1) →
      (∀ z : L, F ((D₀).coverMap z) =
        φ (fun t => z t.val) * ∏ᶠ t : {t // t ∉ T}, Φ t.val (z t.val)) →
      ∀ ψ ∈ kpSelectedPlaceSliceSpan φ q,
        IsKPSelectedLocalInverse D₀ hA S μ i.castSucc i.succ a
          ((n : ℝ) * (l i.castSucc - l i.succ)) q (fun z => 1 - coeff χ v z)
          (fun z => 1 - coeff χ⁻¹ v z) (kpSelectedLocalInverseScale n χ v₀) Set.univ ψ

theorem kpFiniteSelectedInverse : KPFiniteSelectedInverseStatement hζ c hc ρ hJ s hs v i := by
  intro hpair top tg hOpen hπ σ hσ ε hε ω hω H hH hZ ξ hξ ω' hconj l hl χ hχ hχ'
    S hv μ hμ hmass a ha T q F hF φ Φ hΦ hfac ψ hψ
  obtain ⟨B, hB⟩ := exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c hc ρ hJ s hs v (hπ v₀)
  let P := kpFinitePlaceStarSliceCharacter hζ c hc ρ hJ s hs v hOpen hε hω hH hξ B hB
  obtain ⟨hcenter, hslice⟩ := kpFinitePlaceSelectedSlices hζ c hc ρ hJ s hs hpair v
    hOpen hπ hσ hε hω hH hξ B hB
  have hg := selectedLift_projection hζ c hc ρ hJ s hs v i a ha
  have ha' : p ((D₀).coverMap a⁻¹) = (permutation r (Adeles K) w)⁻¹ := by
    rw [map_inv, map_inv, ha, inv_inv]
    exact ((GeneralLinear.permutation_inv r (Adeles K) w).trans
      (congrArg (permutation r (Adeles K)) (Equiv.symm_swap _ _))).symm
  have hg' := selectedLift_projection hζ c hc ρ hJ s hs v i a⁻¹ ha'
  have hc' : (P.weylTwist hg).centralCharacter =
      kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hpair hJ s hs v ω' := by
    rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist]
    exact (congrArg (kpWeylTwist Cᵥ hg) hcenter).trans
      (selectedTwist_center hζ c hc ρ hpair hJ s hs v i σ hσ ω ω' hconj hg)
  have hne : i.castSucc ≠ i.succ := fun h => (Nat.ne_of_lt (Nat.lt_succ_self i.val)) (congrArg Fin.val h)
  let := B.topology
  obtain ⟨f, hf⟩ := hslice F hF T q.property φ Φ hΦ hfac ψ hψ
  obtain ⟨G, hG, hback⟩ := kpFiniteSelectedContinuationPair hζ c hc ρ hpair hJ s hs v B P i
    hv (μ ⟨v, hv⟩) a hg ω ω' χ _ f ψ hg' hcenter hc' hχ hχ' (hχ.norm_onIdeles hl hne) hmass hf
  exact ⟨G, hG, fun ν _ => hback ν⟩

end Langlands.KazhdanPatterson.WeilHilbertSymbol
