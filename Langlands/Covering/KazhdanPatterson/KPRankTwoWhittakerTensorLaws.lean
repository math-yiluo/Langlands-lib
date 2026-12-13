import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerProductInputs
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTensorLaws

/-! # Local induction laws for the rank-two Whittaker tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.Archimedean
open Langlands.Covering.GenuineAutomorphic
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

local notation "E[" p "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
local notation "pr[" p "]" => projection (D.localCocycle (Sum.inr p))
local notation "ec[" p "]" => InfinitePlace.Completion.ringEquivComplexOfIsComplex
  (IsTotallyComplex.isComplex p)
open KPRankTwoGaussExpansion
open GeneralLinear (upperUnipotent)

local notation "V" => KTheory.NumberFieldPlace K
local notation "Place" => NumberField.InfinitePlace K
local notation "G" => Langlands.GeneralLinear 2 ℂ

variable (ε : rootsOfUnity n K →* ℂˣ)

include hj in
theorem kpGenuineExtension_rankTwo_upper_mul (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (w : Place) {χ : ℕ → ℂˣ → ℂ} {f : G → ℂ} (hf : f ∈ principalSeries ℂ 2 χ)
    (b : upperUnipotent 2 (placeCompletion K (.inr w))) (g : (D.localCocycle (.inr w)).Extension) :
    kpGenuineExtension _ (j w) E[w] ε f (kpLocalUpperUnipotentLift D hA (.inr w) b * g) =
      kpGenuineExtension _ (j w) E[w] ε f g := by
  have hu : E[w] b.val ∈ upperUnipotent 2 ℂ := by
    constructor
    · intro i l hl
      change ec[w] (b.val i l) = 0
      rw [b.property.1 hl]
      exact map_zero ec[w]
    · intro i
      change ec[w] (b.val i i) = 1
      rw [b.property.2 i]
      exact map_one ec[w]
  rw [← kpComplexPlaceSplitting_upperUnipotent D hA hj,
    kpGenuineExtension_splitting_mul ε (hj w).2]
  congr 1
  funext y
  have hd : diagonalUnits (1 : Fin 2 → ℂˣ) = 1 := by
    apply Units.ext
    simp [GeneralLinear.Iwasawa.diagonalUnits]
  simpa only [hd, one_mul, Subgroup.coe_mk, Subgroup.coe_one] using
    (hf.2 1 ⟨_, hu⟩ y).trans (hf.2 1 1 y).symm

variable {S : Finset (Global.FinitePlace K)}
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
  (hε : ∀ (a : rootsOfUnity n K) (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S),
    ωStar ⟨_, h⟩ = ε a)

include hε hB in
set_option maxHeartbeats 800000 in
theorem kpGenuineExtension_rankTwo_torus_mul
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = ω m)
    (w : Place) {k : Fin 2 → ℤ} {s : Fin 2 → ℂ}
    (hdiag : ∀ d : Fin 2 → ℂˣ,
      (ω (kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex w)
        ((D.localEmbedding (.inr w)).comp (j w)) (hj.rankTwo_projection D w) d) : ℂ) =
        ∏ i, kpComplexCharacter (k i) (s i) (d i))
    {f : G → ℂ} (hf : f ∈ principalSeries ℂ 2 (kpComplexCharacterFamily k s))
    (m : kpRankTwoWhittakerLocalTorus D S (.inr w)) (g : (D.localCocycle (.inr w)).Extension) :
    kpGenuineExtension _ (j w) E[w] ε f (m * g) =
      (kpLocalSphericalCharacter D (kpRankTwoWhittakerLocalTorus D S) hB ωStar (.inr w) m : ℂ) *
        kpGenuineExtension _ (j w) E[w] ε f g := by
  obtain ⟨t, _, ht⟩ := (mem_localTorus_iff D S (.inr w) m).mp m.property
  let tC : Fin 2 → w.Completionˣ := t
  let d : Fin 2 → ℂˣ := fun i => Units.map ec[w].toMonoidHom (tC i)
  have he : E[w] (pr[w] m) = diagonalUnits d := by
    rw [ht]
    apply Units.ext
    ext i l
    change ec[w] (Matrix.diagonal (fun k => (tC k).val) i l) =
      Matrix.diagonal (fun k => (d k : ℂ)) i l
    by_cases h : i = l
    · subst l
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      rfl
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
  obtain ⟨a, ha⟩ : ∃ a : rootsOfUnity n K, m.val = inl _ a * j w (diagonalUnits d) := by
    have h := eq_inl_mul_splitting (j := j w) (L := E[w]) (hj w).2 m.val
    rw [he] at h
    exact ⟨_, h⟩
  have h := kpRankTwoWhittakerLocalWeight_inr_mul_rootAbs D S hB ωStar j (fun v => (hj v).2)
    (hj.rankTwo_projection D) ε hε ω hle hω w k s hdiag a d 0
  simp only [zero_div, Complex.cpow_zero, mul_one, zero_smul, add_zero] at h
  rw [← weight_of_mem D S hB ωStar m.property, ha, h,
    kpGenuineExtension_inl_mul_splitting_diagonal_mul ε (hj w).2 hf]

open Filter
local notation "T" => kpRankTwoWhittakerLocalTorus D S

include hε hB in
set_option maxHeartbeats 1200000 in
/-- At parameter zero the assembled local factors satisfy normalized induction,
genuineness and right invariance away from the exceptional and infinite places. -/
theorem kpRankTwoWhittakerProductFactors_laws
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : Global.RationalGL K 2 →* D.cocycle.Extension}
    {U : letI := D.adelicTopology
      UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ}
    {L : KPRankTwoWhittakerLevels D S}
    {w₀ : ∀ v : {v : Global.FinitePlace K // v ∈ S}, (D.localCocycle (.inl v.val)).Extension}
    {F : ∀ v : V, (D.localCocycle v).Extension → ℂ}
    (hF : IsKPRankTwoWhittakerTestFamily D U L w₀ F)
    (hFt : ∀ (v : Global.FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ T (.inl v) → F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x *
        F (.inl v) g)
    (hFu : ∀ (v : Global.FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) → F (.inl v) (x * g) = F (.inl v) g)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = ω m)
    {k : Place → Fin 2 → ℤ} {s : Place → Fin 2 → ℂ}
    (hdiag : ∀ w (d : Fin 2 → ℂˣ),
      (ω (kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex w)
        ((D.localEmbedding (.inr w)).comp (j w)) (hj.rankTwo_projection D w) d) : ℂ) =
        ∏ i, kpComplexCharacter (k w i) (s w i) (d i))
    {f : Place → G → ℂ} (hf : ∀ w, f w ∈ principalSeries ℂ 2 (kpComplexCharacterFamily (k w) (s w)))
    (B : Finset V) (hBS : ∀ v ∈ S, Sum.inl v ∈ B) (hBinf : ∀ w : Place, Sum.inr w ∈ B) :
    let P := kpRankTwoWhittakerProductFactors D j ε F f
    D.IsGenuineLocalFactors ε P ∧
    (∀ v (m : T v) g, P v (m * g) = (kpLocalSphericalCharacter D T hB ωStar v m : ℂ) * P v g) ∧
    (∀ v (b : upperUnipotent 2 (placeCompletion K v)) g,
      P v (kpLocalUpperUnipotentLift D hA v b * g) = P v g) ∧
    ∀ v ∉ B, ∀ g, ∀ y ∈ D.liftedLevel v, P v (g * y) = P v g := by
  intro P
  have ht : ∀ v (m : T v) g, P v (m * g) = (kpLocalSphericalCharacter D T hB ωStar v m : ℂ) * P v g := by
    rintro (v | w) m g
    · rw [← weight_of_mem D S hB ωStar m.property]
      exact hFt v _ g m.property
    · exact kpGenuineExtension_rankTwo_torus_mul D hj ε hB ωStar hε ω hle hω w (hdiag w) (hf w) m g
  refine ⟨⟨?_, ?_⟩, ht, ?_, ?_⟩
  · intro v a g
    have hm := inl_mem_localTorus D S v a
    rw [ht v ⟨_, hm⟩ g, ← weight_of_mem D S hB ωStar hm, weight_inl D S hB ωStar ε hε]
  · exact (show ∀ᶠ v in cofinite, v ∉ B from B.finite_toSet.compl_mem_cofinite).mono
      (kpRankTwoWhittakerProductFactors_level D j ε hF f hBS hBinf)
  · rintro (v | w) b g
    · exact hFu v _ g (kpLocalUpperUnipotentLift_mem_kpRankTwoWhittakerLocalUnipotent D U hA _ b)
    · exact kpGenuineExtension_rankTwo_upper_mul D hj ε hA w (hf w) b g
  · rintro (v | w) hv g y hy
    · have h : v ∉ S := fun h => hv (hBS v h)
      exact hF.1 v y (by simpa only [KPRankTwoWhittakerLevels.localLevel, dite_eq_right h] using hy) g
    · exact (hv (hBinf w)).elim

end Langlands.KazhdanPatterson
