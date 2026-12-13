import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTensorSmooth
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerOpenLevel
import Langlands.Covering.GenuineEnvelopingDerivatives

/-! # The initial Whittaker section of the adelic induced representation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Global Langlands.Covering.GenuineAutomorphic
open NumberField (IsTotallyComplex)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "Place" => NumberField.InfinitePlace K
local notation "G" => Langlands.GeneralLinear 2 ℂ
variable {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

local notation "p" => kpNumberFieldAdelicProjection D
open Langlands.Archimedean KPRankTwoGaussExpansion

variable {S : Finset (Global.FinitePlace K)}
local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "T" => kpRankTwoWhittakerLocalTorus D S

set_option maxHeartbeats 1600000 in
/-- Assemble the section for the extended torus character, including its
pointwise factorization and its invariance outside the specified places. -/
theorem exists_kpRankTwoWhittakerTensor
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : Global.RationalGL K 2 →* D.cocycle.Extension}
    {U : letI := D.adelicTopology
      UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ}
    {L : KPRankTwoWhittakerLevels D S}
    (hL : ∀ v, IsOpen (KPRankTwoWhittakerLevels.localLevel D L v :
      Set (D.localCocycle (.inl v)).Extension))
    (ε : rootsOfUnity n K →* ℂˣ) (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hω : IsKPRankTwoWhittakerCharacter D L σ ε ω)
    (ωStar : H →* ℂˣ) (hStar : IsKPRankTwoWhittakerExtension D L σ ω ωStar)
    (hB : H ≤ borelPreimage p)
    {w₀ : ∀ v : {v : Global.FinitePlace K // v ∈ S}, (D.localCocycle (.inl v.val)).Extension}
    {F : ∀ v : V, (D.localCocycle v).Extension → ℂ}
    (hF : IsKPRankTwoWhittakerTestFamily D U L w₀ F)
    (hFt : ∀ (v : Global.FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ T (.inl v) → F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x *
        F (.inl v) g)
    (hFu : ∀ (v : Global.FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) → F (.inl v) (x * g) = F (.inl v) g)
    {k : Place → Fin 2 → ℤ} {s : Place → Fin 2 → ℂ}
    (hdiag : ∀ w (d : Fin 2 → ℂˣ),
      (ω (kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex w)
        ((D.localEmbedding (.inr w)).comp (j w)) (hj.rankTwo_projection D w) d) : ℂ) =
        ∏ i, kpComplexCharacter (k w i) (s w i) (d i))
    {f : Place → G → ℂ} (hf : ∀ w, f w ∈ principalSeries ℂ 2 (kpComplexCharacterFamily (k w) (s w)))
    (B : Finset V) (hBS : ∀ v ∈ S, Sum.inl v ∈ B) (hBinf : ∀ w : Place, Sum.inr w ∈ B) :
    let P := kpRankTwoWhittakerProductFactors D j ε F f
    letI := D.adelicTopology
    ∃ φ ∈ borelInducedFunctions p U H hB ωStar,
      (∀ x : D.RestrictedLocalCovers, φ (D.coverMap x) = ∏ᶠ v, P v (x v)) ∧
      ∀ y ∈ D.liftedLevelAway (B : Set V), ∀ g, φ (g * y) = φ g := by
  let P := kpRankTwoWhittakerProductFactors D j ε F f
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hle, hcont, hrest, _⟩ := hStar.1
  have hε (a : rootsOfUnity n K) (ha : inl D.cocycle a ∈ H) : ωStar ⟨_, ha⟩ = ε a :=
    (hrest ⟨_, inl_mem_kpPowerCenterPreimage D 0 a⟩).trans (hω.2.1.2.1 a)
  obtain ⟨hP, ht, hu, hr⟩ := kpRankTwoWhittakerProductFactors_laws D hj ε hB ωStar hε hA
    hF hFt hFu ω hle hrest hdiag hf B hBS hBinf
  have hsmooth := isArchimedeanSmooth_kpRankTwoWhittakerTensor D hj hOpen hπ ε F f
    (fun w => (hf w).1) hP
  have hlevel := hasFiniteLevel_restrictedTensor_of_kpRankTwoWhittakerLevels D L hOpen hπ hL hP hF.1
  refine ⟨D.restrictedTensor P, ?_, hP.restrictedTensor_coverMap,
    IsGenuineLocalFactors.restrictedTensor_mul_mem_liftedLevelAway D hP _ hr⟩
  refine ⟨continuous_of_archimedeanSmooth_of_hasFiniteLevel
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ) hsmooth hlevel, hsmooth, hlevel, ?_, ?_⟩
  · exact IsGenuineLocalFactors.restrictedTensor_kpAdelicLocalProduct_mul D T hB ωStar hP
      (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D T (localTorus_le_preimage D S)) hcont ht
  · intro a b h X g
    exact IsGenuineLocalFactors.restrictedTensor_unipotentLift_mul D hA hP hu U h X g

end Langlands.KazhdanPatterson
