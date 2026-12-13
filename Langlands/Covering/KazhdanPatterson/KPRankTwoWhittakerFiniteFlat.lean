import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussKubotaFactors
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalData
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerFiniteHeight
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerLocalVanishing

/-! # Flatness of the rank-two finite test sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open KPRankTwoGaussExpansion (weight_inl inl_mem_localTorus localTorus_le_preimage)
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

local notation "E[" v "]" => NormalizedTwoCocycle.Extension (D.localCocycle (Sum.inl v))
local notation "π[" v "]" => projection (D.localCocycle (Sum.inl v))
local notation "T[" v "]" => kpRankTwoWhittakerLocalTorus D S (Sum.inl v)
local notation "N[" v "]" => kpRankTwoWhittakerLocalUnipotent D U (Sum.inl v)
local notation "W[" v "]" => kpRankTwoWhittakerLocalWeight D S hB ωStar (Sum.inl v)
local notation "R[" v "]" => kpRankTwoLocalRootAbs D (Sum.inl v)
local notation "I[" v "]" => GeneralLinearGroup.integralSubgroup (Fin 2)
  (kpNumberFieldIntegralRings (K := K) (Sum.inl v))

variable (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
  (F : ℂ → ∀ v : KTheory.NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)
  (hF : ∀ z, IsKPRankTwoWhittakerTestFamily D U L (fun v => w₀ v.val) (F z))
  (hFt : ∀ (z : ℂ) (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
      F z (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x *
        ((kpRankTwoLocalRootAbs D (.inl v) x : ℂ) ^ (z / 2)) * F z (.inl v) g)
  (hFu : ∀ (z : ℂ) (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) → F z (.inl v) (x * g) = F z (.inl v) g)

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension] in
include hFt hε in
theorem kpRankTwoWhittakerTestFamily_inl_mul (z : ℂ) (v : FinitePlace K)
    (b : rootsOfUnity n K) (g : E[v]) :
    F z (.inl v) (inl _ b * g) = ε b * F z (.inl v) g := by
  have hr : R[v] (inl _ b) = 1 := by
    let e : KTheory.placeCompletion K (.inl v) ≃+* FiniteCompletion K v := finitePlaceCompletionRingEquiv v
    change ‖e
      ((1 : Matrix (Fin 2) (Fin 2) (KTheory.placeCompletion K (.inl v))) 0 0 /
        (1 : Matrix (Fin 2) (Fin 2) (KTheory.placeCompletion K (.inl v))) 1 1)‖ = 1
    simp
  rw [hFt z v _ _ (inl_mem_localTorus D S _ b), weight_inl D S hB ωStar ε hε,
    hr, Complex.ofReal_one, Complex.one_cpow, mul_one]

include hF hFt hε hεinj in
/-- Separation by an integral torus element forces vanishing at every parameter. -/
theorem kpRankTwoWhittakerTestFamily_eq_zero_of_separating (z : ℂ) {v : FinitePlace K}
    (hv : v ∉ S) {t : E[v]}
    (hsep : ∃ k ∈ D.liftedLevel (.inl v), k ∈ T[v] ∧
      ∃ b : rootsOfUnity n K, b ≠ 1 ∧ ⁅t, k⁆ = inl _ b) : F z (.inl v) t = 0 := by
  obtain ⟨k, hk, hkT, b, hb, hcomm⟩ := hsep
  have hlev : k ∈ KPRankTwoWhittakerLevels.localLevel D L v := by
    simpa [KPRankTwoWhittakerLevels.localLevel, hv] using hk
  have he := hFt z v k 1 hkT
  have h1 := (hF z).1 v k hlev 1
  rw [one_mul, (hF z).2.1 v hv] at h1
  rw [mul_one, h1, (hF z).2.1 v hv, mul_one] at he
  have htk : t * k = ⁅t, k⁆ * (k * t) := by rw [commutatorElement_def]; group
  have h := (hF z).1 v k hlev t
  rw [htk, hcomm, kpRankTwoWhittakerTestFamily_inl_mul D hB ωStar ε hε F hFt,
    hFt z v k t hkT, ← he, one_mul] at h
  by_contra hn
  apply hb
  apply hεinj
  rw [map_one]
  exact Units.ext (mul_right_cancel₀ hn (h.trans (one_mul _).symm))

include hF hFt hFu hε hεinj in
set_option maxHeartbeats 1200000 in
/-- The finite factors of the test family are exactly the local height twists
of the factors at zero. The separation hypothesis is the tame torus commutator law. -/
theorem kpRankTwoWhittakerTestFamily_eq_height_mul
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (hconj : ∀ (v : FinitePlace K), v ∈ S → ∀ k ∈ KPRankTwoWhittakerLevels.localLevel D L v,
      (w₀ v)⁻¹ * k * w₀ v ∈ KPRankTwoWhittakerLevels.localLevel D L v)
    (hsep : ∀ (v : FinitePlace K), v ∉ S → ∀ t ∈ kpLocalTorusPreimage D (.inl v),
      t ∉ T[v] → ∃ k ∈ D.liftedLevel (.inl v), k ∈ T[v] ∧
        ∃ b : rootsOfUnity n K, b ≠ 1 ∧ ⁅t, k⁆ = inl _ b)
    (z : ℂ) (v : FinitePlace K) (x : E[v]) :
    F z (.inl v) x = kpLocalHeightCharacter D (z • kpRankTwoRootDirection) (.inl v) x *
      F 0 (.inl v) x := by
  by_cases hn : ∃ w, F w (.inl v) x ≠ 0
  case neg =>
    have he (w : ℂ) : F w (.inl v) x = 0 := not_ne_iff.mp fun h => hn ⟨w, h⟩
    rw [he, he, mul_zero]
  obtain ⟨w, hw⟩ := hn
  have hdec : ∃ t ∈ T[v], ∃ u ∈ N[v], ∃ k : E[v], π[v] k ∈ I[v] ∧
      (∀ a, F a (.inl v) k = 1) ∧ x = t * u * k := by
    by_cases hv : v ∈ S
    · obtain ⟨t, ht, u, hu, k, hk, he⟩ := ((hF w).2.2 ⟨v, hv⟩).2.2 x hw
      refine ⟨t, ht, u, hu, k * w₀ v, ?_, ?_, he.trans (mul_assoc _ _ _)⟩
      · rw [map_mul, ((hF w).2.2 ⟨v, hv⟩).1]
        exact (I[v]).mul_mem (L.integral_of_mem D v hk) (permutation_mem_integralSubgroup _ _)
      · intro a
        have h := (hF a).1 v _ (hconj v hv k hk) (w₀ v)
        rw [← mul_assoc (w₀ v), ← mul_assoc, mul_inv_cancel, one_mul] at h
        exact h.trans ((hF a).2.2 ⟨v, hv⟩).2.1
    · obtain ⟨t, ht, u, hu, k, hk, he⟩ := exists_kpRankTwoWhittakerIwasawa D U hA v (L.tameAway v hv) x
      have hlev : k ∈ KPRankTwoWhittakerLevels.localLevel D L v := by
        simpa [KPRankTwoWhittakerLevels.localLevel, hv] using hk
      refine ⟨t, ?_, u, hu, k, L.integral_of_mem D v hlev, ?_, he⟩
      · by_contra hnt
        have hzero := kpRankTwoWhittakerTestFamily_eq_zero_of_separating D U L hB ωStar ε hεinj hε
          w₀ F hF hFt w hv (hsep v hv t ht hnt)
        have hum := mem_kpLocalLiftedUnipotent_of_mem_kpRankTwoWhittakerLocalUnipotent D U hA hu
        have hconj : t * u * t⁻¹ ∈ N[v] := by
          obtain ⟨m, hm⟩ := conj_mem_kpLocalLiftedUnipotent D hA _ ht hum
          rw [← hm]
          exact kpLocalUpperUnipotentLift_mem_kpRankTwoWhittakerLocalUnipotent D U hA _ m
        apply hw
        rw [he, (hF w).1 v k hlev, show t * u = (t * u * t⁻¹) * t by group,
          hFu w v _ _ hconj, hzero]
      · intro a
        simpa only [one_mul, (hF a).2.1 v hv] using (hF a).1 v k hlev 1
  obtain ⟨t, ht, u, hu, k, hk, hk1, rfl⟩ := hdec
  rw [kpLocalHeightCharacter_kpRankTwoRootDirection D U v (localTorus_le_preimage D S _ ht) hu hk,
    mul_assoc t u k, hFt z v _ _ ht, hFt 0 v _ _ ht, hFu z v _ _ hu, hFu 0 v _ _ hu,
    hk1, hk1, zero_div, Complex.cpow_zero, mul_one, mul_one, mul_one, mul_comm]

open KTheory (placeCompletion)
open KPRankTwoGaussExpansion
open scoped NumberField

local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The arithmetic and Kubota conditions give the conjugation hypothesis of
`kpRankTwoWhittakerTestFamily_eq_height_mul`. -/
theorem kpRankTwoWhittakerLevels_conj_mem_of_kubota
    {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) (hS : ∀ v : FinitePlace K, v ∈ S ↔ 𝔄 ≤ v.asIdeal)
    (hI : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)),
      x ∈ L.idealAt v ↔ ∃ a ∈ 𝔄, ∃ z : O (.inl v.val),
        (x : placeCompletion K (.inl v.val)) =
          algebraMap K (placeCompletion K (.inl v.val)) ((a : 𝓞 K) : K) * z)
    (hpow : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)), x ∈ L.idealAt v →
      ∃ a : placeCompletion K (.inl v.val), a ^ n = 1 + (x : placeCompletion K (.inl v.val)))
    (u : ∀ v : FinitePlace K, Multiplicative (placeCompletion K (.inl v)) →* E[v])
    (hu : ∀ (v : FinitePlace K) (x : Multiplicative (placeCompletion K (.inl v))),
      u v x ∈ N[v] ∧ (π[v] (u v x)).val 0 1 = Multiplicative.toAdd x)
    (hw : ∀ v : FinitePlace K, π[v] (w₀ v) =
      GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
    (hKub : IsKPRankTwoKubotaLevel D L u w₀)
    (v : FinitePlace K) (hv : v ∈ S) (k : E[v]) (hk : k ∈ KPRankTwoWhittakerLevels.localLevel D L v) :
    (w₀ v)⁻¹ * k * w₀ v ∈ KPRankTwoWhittakerLevels.localLevel D L v := by
  have he : 1 ≤ idealOrder 𝔄 v := one_le_idealOrder h𝔄 ((hS v).mp hv)
  have hunit (x : O (.inl v)) (hx : x ∈ L.idealAt ⟨v, hv⟩) : IsUnit (1 + x) :=
    isUnit_one_add_of_lattice v x (e := (idealOrder 𝔄 v : ℤ)) (by exact_mod_cast he)
      ((mem_idealAt_iff_lattice h𝔄 v _ (hI ⟨v, hv⟩) _).mp ⟨x, hx, rfl⟩)
  rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_left hv] at hk ⊢
  refine kubota_conj_weyl_inv_mem D L u w₀ ?_ hw hKub ⟨v, hv⟩ hunit (hpow ⟨v, hv⟩) hk
  intro w x
  have h := projection_of_mem_localUnipotent D U (hu w x).1
  rw [(hu w x).2] at h
  exact h

end Langlands.KazhdanPatterson
