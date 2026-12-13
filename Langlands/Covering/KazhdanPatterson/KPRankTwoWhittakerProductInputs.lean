import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerArchimedeanProduct
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerMixedLift
import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinWhittakerProductStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionPlaceField
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueRationalInvariance
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension

/-! # Local data for the rank-two Eisenstein product expansion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NumberField (IsTotallyComplex)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Archimedean
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "Place" => NumberField.InfinitePlace K

/-- The self-dual finite measures give the integers volume one away from `S`. -/
theorem IsKPRankTwoSelfDualHaar.volume_integers {ψ : AddChar (Adeles K) Circle}
    {S : Finset (FinitePlace K)} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    {v : FinitePlace K} (hv : v ∉ S) {μ : @Measure (placeCompletion K (.inl v)) (borel _)}
    (hμ : IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) μ) :
    μ (O (.inl v) : Set (placeCompletion K (.inl v))) = 1 := by
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have he : {x : placeCompletion K (.inl v) | ∀ y ∈ O (.inl v),
      (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (x * y) = 1} =
      (O (.inl v) : Set (placeCompletion K (.inl v))) := by
    ext x
    exact KPRankTwoGaussExpansion.conductor_iff v ψ hψ hv x
  have h := hμ.2
  rw [he] at h
  generalize μ (O (.inl v) : Set (placeCompletion K (.inl v))) = a at h ⊢
  rcases le_total a 1 with hle | hge
  · exact le_antisymm hle (calc 1 = a * a := h.symm
                                _ ≤ a * 1 := by gcongr
                                _ = a := mul_one _)
  · exact le_antisymm (calc a = a * 1 := (mul_one _).symm
                            _ ≤ a * a := by gcongr
                            _ = 1 := h) hge

/-- Nonvanishing of a single Jacquet integral ensures that no member of a flat
family is the zero section. -/
theorem IsKPComplexFlatFamily.ne_zero_of_jacquet {r : ℕ} {k : Fin r → ℤ}
    {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ} (hF : IsKPComplexFlatFamily k F)
    {s : Fin r → ℂ} (hJ : kpComplexCoordinateJacquetIntegral (F s) ≠ 0) (t : Fin r → ℂ) :
    F t ≠ 0 := by
  intro ht
  have he : F s = 0 := ComplexPrincipalSeriesExtension.eq_of_eqOn_unitary (hF.1 s)
    (Submodule.zero_mem _) fun g hg => by rw [hF.2 s t g hg, ht]
  apply hJ
  rw [he, kpComplexCoordinateJacquetIntegral]
  simp only [kpComplexCoordinateJacquetIntegrand, Pi.zero_apply, mul_zero, integral_zero]

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- All unipotent lift families for a given rational splitting agree. -/
theorem kpRankTwoUnipotentLiftFamily_eq [TopologicalSpace D.cocycle.Extension]
    {σ : RationalGL K 2 →* D.cocycle.Extension} (U U' : UnipotentLiftFamily p σ) : U = U' := by
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a =>
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have h : @U.lift = @U'.lift := by
    funext a b hab
    exact UnipotentLiftFamily.lift_eq (kpNumberFieldAdelicProjection_ker_commute D)
      (NeZero.pos n) (kpNumberFieldAdelicProjection_ker_pow D hA) U U' hab
  cases U
  cases U'
  cases h
  rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]

variable [IsTotallyComplex K] (j : KPComplexPlaceLiftFamily D)
  (ε : rootsOfUnity n K →* ℂˣ)

/-- Keep the prescribed finite factors and insert the genuine extensions at infinity. -/
def kpRankTwoWhittakerProductFactors (F : ∀ v : V, (D.localCocycle v).Extension → ℂ)
    (G : Place → Langlands.GeneralLinear 2 ℂ → ℂ) : ∀ v : V, (D.localCocycle v).Extension → ℂ
  | .inl v => F (.inl v)
  | .inr w => kpGenuineExtension (D.localCocycle (.inr w)) (j w)
      (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex w) 2) ε (G w)

theorem kpRankTwoWhittakerProductFactors_ne_zero (hj : IsKPComplexPlaceSplitting D j)
    {σ : RationalGL K 2 →* E} {U : letI := D.adelicTopology
      UnipotentLiftFamily p σ} {S : Finset (FinitePlace K)} {L : KPRankTwoWhittakerLevels D S}
    {w₀ : ∀ v : {v : FinitePlace K // v ∈ S}, (D.localCocycle (.inl v.val)).Extension}
    {F : ∀ v : V, (D.localCocycle v).Extension → ℂ}
    (hF : IsKPRankTwoWhittakerTestFamily D U L w₀ F)
    {G : Place → Langlands.GeneralLinear 2 ℂ → ℂ} (hG : ∀ w, G w ≠ 0) (v : V) :
    kpRankTwoWhittakerProductFactors D j ε F G v ≠ 0 := by
  intro h
  cases v with
  | inl v =>
    change F (.inl v) = 0 at h
    by_cases hv : v ∈ S
    · have h₁ := (hF.2.2 ⟨v, hv⟩).2.1
      change F (.inl v) (w₀ ⟨v, hv⟩) = 1 at h₁
      simp [h] at h₁
    · have h₁ := hF.2.1 v hv
      simp [h] at h₁
  | inr w =>
    apply hG w
    funext g
    exact (kpGenuineExtension_splitting ε (j := j w) (hj w).2 (G w) g).symm.trans
      (congrFun h (j w g))

theorem kpRankTwoWhittakerProductFactors_level
    {σ : RationalGL K 2 →* E} {U : letI := D.adelicTopology
      UnipotentLiftFamily p σ} {S : Finset (FinitePlace K)} {L : KPRankTwoWhittakerLevels D S}
    {w₀ : ∀ v : {v : FinitePlace K // v ∈ S}, (D.localCocycle (.inl v.val)).Extension}
    {F : ∀ v : V, (D.localCocycle v).Extension → ℂ}
    (hF : IsKPRankTwoWhittakerTestFamily D U L w₀ F)
    (G : Place → Langlands.GeneralLinear 2 ℂ → ℂ) {T : Finset V}
    (hTS : ∀ v ∈ S, Sum.inl v ∈ T) (hT : ∀ w : Place, Sum.inr w ∈ T)
    (v : V) (hv : v ∉ T) (x : (D.localCocycle v).Extension) (hx : x ∈ D.liftedLevel v) :
    kpRankTwoWhittakerProductFactors D j ε F G v x = 1 := by
  cases v with
  | inr w => exact (hv (hT w)).elim
  | inl v =>
    have hv' : v ∉ S := fun h => hv (hTS v h)
    have hx' : x ∈ KPRankTwoWhittakerLevels.localLevel D L v := by
      simpa [KPRankTwoWhittakerLevels.localLevel, hv'] using hx
    change F (.inl v) x = 1
    simpa only [one_mul, hF.2.1 v hv'] using hF.1 v x hx' 1

omit [NeZero n] in
theorem IsKPComplexPlaceSplitting.rankTwo_weyl (hj : IsKPComplexPlaceSplitting D j)
    (w : Place) :
    projection (D.localCocycle (.inr w)) (j w (GeneralLinear.permutation 2 ℂ Fin.revPerm)) =
      GeneralLinear.permutation 2 (placeCompletion K (.inr w)) Fin.revPerm := by
  apply (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex w) 2).injective
  rw [(hj w).2]
  symm
  apply Units.ext
  apply Matrix.ext
  intro i l
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex w)
  change e ((GeneralLinear.permutation 2 w.Completion Fin.revPerm).val i l) =
    (GeneralLinear.permutation 2 ℂ Fin.revPerm).val i l
  rw [GeneralLinear.permutation_entry, GeneralLinear.permutation_entry]
  split_ifs <;> simp

end Langlands.KazhdanPatterson
