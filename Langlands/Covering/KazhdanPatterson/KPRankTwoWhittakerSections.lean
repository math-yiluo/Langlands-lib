import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTensor
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTorusSupport
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerFlatProduct
import Langlands.Covering.KazhdanPatterson.KPRationalTorusSumPureTensor

/-! # The pair of sections for the rank-two Whittaker calculation -/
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
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {σ : RationalGL K 2 →* D.cocycle.Extension}
  (U : letI := D.adelicTopology
    UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  {S : Finset (FinitePlace K)} (L : KPRankTwoWhittakerLevels D S)
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
  (ε : rootsOfUnity n K →* ℂˣ) (hεinj : Function.Injective ε)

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
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
open Filter Langlands.Archimedean
open NumberField (IsTotallyComplex)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection)

include hF hFt hFu hεinj in
set_option maxHeartbeats 2400000 in
/-- The tensor section and its rational torus sum, with the factorization
needed along the root line. -/
theorem exists_kpRankTwoWhittakerSections
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K 2 γ)
    (hL : ∀ v, IsOpen (KPRankTwoWhittakerLevels.localLevel D L v :
      Set (D.localCocycle (.inl v)).Extension))
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hω : IsKPRankTwoWhittakerCharacter D L σ ε ω)
    (hStar : IsKPRankTwoWhittakerExtension D L σ ω ωStar)
    (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers)
    (hy : ∀ t, D.coverMap (y t) = σ (diagonalMatrixUnits K t))
    (hle : torusScalarPowerSubgroup (U := Kˣ) 0 n 2 ≤ kpRationalPowerCenterTorus D 0 σ)
    (hcent : ∀ m ∈ kpPowerCenterPreimage D 0, ∀ t : Fin 2 → Kˣ,
      m * σ (diagonalMatrixUnits K t) = σ (diagonalMatrixUnits K t) * m)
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
    (hdiag : ∀ w (d : Fin 2 → ℂˣ),
      (ω (kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex w)
        ((D.localEmbedding (.inr w)).comp (j w)) (hj.rankTwo_projection D w) d) : ℂ) =
        ∏ i, kpComplexCharacter (k w i) (s w i) (d i))
    : letI := D.adelicTopology
      ∃ f₀ ∈ kpEisensteinSections D 0 σ hOpen hπ hA hσ ω,
      ∃ f ∈ borelInducedFunctions p U (kpRankTwoWhittakerAdelicTorus D S) hB ωStar,
        (∀ g : E, f₀ g = ∑' t : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ,
          f (σ (diagonalMatrixUnits K (Quotient.out t)) * g)) ∧
        (∀ x ∈ D.liftedLevelAway (T : Set V), ∀ g : E, f (g * x) = f g) ∧
        ∀ (z : ℂ) (x : D.RestrictedLocalCovers),
          flatBorelFamily p f (z • kpRankTwoRootDirection) (D.coverMap x) =
            ∏ᶠ v, kpRankTwoWhittakerProductFactors D j ε (F z)
              (fun w => G w (s w + z • kpRankTwoRootDirection)) v (x v) := by
  let := D.adelicTopology
  obtain ⟨hc, hω'⟩ := hStar.1
  have hε (a : rootsOfUnity n K) (ha : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S) :
      ωStar ⟨_, ha⟩ = ε a :=
    (hω'.2.1 ⟨_, inl_mem_kpPowerCenterPreimage D 0 a⟩).trans (hω.2.1.2.1 a)
  obtain ⟨f, hf, hfac, hinv⟩ := exists_kpRankTwoWhittakerTensor D hj hOpen hπ hA hL ε ω hω
    ωStar hStar hB (hF 0) (by simpa using hFt 0) (hFu 0) hdiag
    (fun w => (hG w).1 (s w)) T hTS hT
  refine ⟨fun g => ∑' t : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ,
    f (σ (diagonalMatrixUnits K (Quotient.out t)) * g), ?_, f, hf, fun _ => rfl, hinv,
    flatBorelFamily_eq_kpRankTwoWhittakerProductFactors D U L hB ωStar ε hεinj hε w₀ F hF hFt hFu
      hA hconj hsep hj s hG T hTS hT hfac⟩
  refine tsum_rationalTorus_mem_kpEisensteinSections hσ hB hOpen hπ hA ω hc hω' hcent ?_ ?_
  · rwa [← kpRankTwoUnipotentLiftFamily_eq D U (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)]
  refine kpRankTwoWhittakerTensor_locallyFinite D (S := S) hσ y hy hOpen hle hfac T
    (kpRankTwoWhittakerProductFactors_level D j ε (hF 0) _ hTS hT) ?_ ?_
  · rintro (v | w) hv g k hk
    · have h : v ∉ S := fun h => hv (hTS v h)
      exact (hF 0).1 v k (by simpa only [KPRankTwoWhittakerLevels.localLevel, dite_eq_right h]
        using hk) g
    · exact (hv (hT w)).elim
  · intro v hv m hm hnt
    exact kpRankTwoWhittakerTestFamily_eq_zero_of_separating D U L hB ωStar ε hεinj hε w₀ F hF hFt
      0 hv (hsep v hv m hm hnt)

end Langlands.KazhdanPatterson
