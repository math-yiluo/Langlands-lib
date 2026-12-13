import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerFiniteFlat
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerComplexFlat
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerProductInputs

/-! # Flat deformation of the rank-two Whittaker tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {σ : RationalGL K 2 →* D.cocycle.Extension}
  (U : letI := D.adelicTopology
    UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  {S : Finset (FinitePlace K)} (L : KPRankTwoWhittakerLevels D S)
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
  (ε : rootsOfUnity n K →* ℂˣ) (hεinj : Function.Injective ε)
  (hε : ∀ (a : rootsOfUnity n K) (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S),
    ωStar ⟨_, h⟩ = ε a)

local notation "T[" v "]" => kpRankTwoWhittakerLocalTorus D S (Sum.inl v)

variable (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
  (F : ℂ → ∀ v : KTheory.NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)
  (hF : ∀ z, IsKPRankTwoWhittakerTestFamily D U L (fun v => w₀ v.val) (F z))
  (hFt : ∀ (z : ℂ) (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
      F z (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x *
        ((kpRankTwoLocalRootAbs D (.inl v) x : ℂ) ^ (z / 2)) * F z (.inl v) g)
  (hFu : ∀ (z : ℂ) (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) → F z (.inl v) (x * g) = F z (.inl v) g)


variable [NumberField.IsTotallyComplex K]
local notation "V" => KTheory.NumberFieldPlace K
local notation "Place" => NumberField.InfinitePlace K
local notation "Parameters" => Fin 2 → ℂ

include hF hFt hFu hε hεinj in
set_option maxHeartbeats 1600000 in
/-- Factorization of the initial tensor propagates along the whole root line. -/
theorem flatBorelFamily_eq_kpRankTwoWhittakerProductFactors
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (hconj : ∀ (v : FinitePlace K), v ∈ S → ∀ k ∈ KPRankTwoWhittakerLevels.localLevel D L v,
      (w₀ v)⁻¹ * k * w₀ v ∈ KPRankTwoWhittakerLevels.localLevel D L v)
    (hsep : ∀ (v : FinitePlace K), v ∉ S → ∀ t ∈ kpLocalTorusPreimage D (.inl v),
      t ∉ T[v] → ∃ k ∈ D.liftedLevel (.inl v), k ∈ T[v] ∧
        ∃ b : rootsOfUnity n K, b ≠ 1 ∧ ⁅t, k⁆ = inl _ b)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    {k : Place → Fin 2 → ℤ} (s : Place → Parameters)
    {G : Place → Parameters → Langlands.GeneralLinear 2 ℂ → ℂ}
    (hG : ∀ w, IsKPComplexFlatFamily (k w) (G w))
    (T : Finset V) (hTS : ∀ v ∈ S, Sum.inl v ∈ T) (hT : ∀ w : Place, Sum.inr w ∈ T)
    {f : D.cocycle.Extension → ℂ}
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) =
      ∏ᶠ v, kpRankTwoWhittakerProductFactors D j ε (F 0) (fun w => G w (s w)) v (x v))
    (z : ℂ) (x : D.RestrictedLocalCovers) :
    flatBorelFamily (kpNumberFieldAdelicProjection D) f (z • kpRankTwoRootDirection) (D.coverMap x) =
      ∏ᶠ v, kpRankTwoWhittakerProductFactors D j ε (F z)
        (fun w => G w (s w + z • kpRankTwoRootDirection)) v (x v) := by
  rw [flatBorelFamily_coverMap_eq_finprod D _ _ T.finite_toSet
    (kpRankTwoWhittakerProductFactors_level D j ε (hF 0) _ hTS hT) hf]
  apply finprod_congr
  intro v
  cases v with
  | inl v => exact (kpRankTwoWhittakerTestFamily_eq_height_mul D U L hB ωStar ε hεinj hε
      w₀ F hF hFt hFu hA hconj hsep z v (x (.inl v))).symm
  | inr w => exact (kpGenuineExtension_rankTwo_eq_height_mul D hj ε w (hG w) (s w) z
      (x (.inr w))).symm

end Langlands.KazhdanPatterson
