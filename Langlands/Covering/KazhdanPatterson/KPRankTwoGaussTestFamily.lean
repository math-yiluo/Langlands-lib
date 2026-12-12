import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussKubotaSection
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussLifts

/-! # Finite factors of the rank-two Whittaker test family -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex)
open KTheory (placeCompletion)
open Langlands.Global
open Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open Langlands.GeneralLinear (upperUnipotent)
open NormalizedTwoCocycle.Extension (projection)
open KPRankTwoGaussExpansion
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "T" => kpRankTwoWhittakerLocalTorus D S

/-- In rank two the canonical upper splitting is the upper root lift. -/
theorem exists_localUpper_eq_kpLocalUpperUnipotentLift (v : V)
    (b : upperUnipotent 2 (placeCompletion K v)) :
    ∃ x, localUpper D v x = kpLocalUpperUnipotentLift D coefficient_pow v b := by
  let R := placeCompletion K v
  let A : Multiplicative R →* upperUnipotent 2 R :=
    upperTransvectionHom (show (0 : Fin 2) < 1 from Fin.zero_lt_one)
  let L := kpLocalUpperUnipotentLift D coefficient_pow v
  have hL : L.comp A = localUpper D v := by
    apply eq_upperHom _ n (degree_ne_zero v) coefficient_pow
    intro x
    rw [MonoidHom.comp_apply]
    exact (projection_kpLocalUpperUnipotentLift D coefficient_pow v (A x)).trans
      (Units.ext rfl)
  let x := Multiplicative.ofAdd ((b.val : Matrix (Fin 2) (Fin 2) R) 0 1)
  have hb : A x = b := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.transvection (0 : Fin 2) 1 (Multiplicative.toAdd x) =
      (b.val : Matrix (Fin 2) (Fin 2) R)
    have h₁₀ : b.val 1 0 = 0 := b.property.1 Fin.zero_lt_one
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transvection, x, h₁₀]
  exact ⟨x, (congrArg (fun f : Multiplicative R →* E[v] => f x) hL).symm.trans
    (congrArg L hb)⟩

/-- The Whittaker inducing torus lies in the preimage of the Borel subgroup. -/
theorem gaussAdelicTorus_le_borel :
    kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D) :=
  (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D T (localTorus_le_preimage D S)).trans
    (kpAdelicTorusPreimage_le_borelPreimage D)

/-- The spherical Whittaker test vector with the normalized torus character. -/
def gaussTameTestVector
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
    (v : FinitePlace K) : E[.inl v] → ℂ :=
  kpLocalSphericalVector D coefficient_pow (.inl v) (T (.inl v))
    (kpLocalSphericalCharacter D T hB ωStar (.inl v))

set_option maxHeartbeats 600000 in
private theorem gaussTameTestVector_laws
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
    (L : KPRankTwoWhittakerLevels D S) (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    {v : FinitePlace K} (hv : v ∉ S) :
    let f := C.gaussTameTestVector hB ωStar v
    let ν := kpRankTwoWhittakerLocalWeight D S hB ωStar
    IsRightInvariantUnder (KPRankTwoWhittakerLevels.localLevel D L v) f ∧ f 1 = 1 ∧
      (∀ m ∈ T (.inl v), ∀ g, f (m * g) = ν (.inl v) m * f g) ∧
      ∀ (b : upperUnipotent 2 (placeCompletion K (.inl v))) g,
        f (kpLocalUpperUnipotentLift D coefficient_pow (.inl v) b * g) = f g := by
  let H := T (.inl v)
  let δ := kpLocalSphericalCharacter D T hB ωStar (.inl v)
  have hχ (m : H) (hm : (m : E[.inl v]) ∈ (D).liftedLevel (.inl v)) : δ m = 1 := by
    apply Units.ext
    exact (weight_of_mem D S hB ωStar m.property).symm.trans
      (weight_eq_one_of_mem_liftedLevel D S hB ωStar L hL hv hm m.property)
  have hT := localTorus_le_preimage D S (.inl v)
  have hmul := kpLocalSphericalVector_mul D coefficient_pow (.inl v) δ
    (L.tameAway v hv) hT hχ
  refine ⟨?_, kpLocalSphericalVector_one D coefficient_pow (.inl v) δ
    (L.tameAway v hv) hT hχ, ?_, ?_⟩
  · intro k hk g
    have hk' : k ∈ (D).liftedLevel (.inl v) := by
      rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hv] at hk
      exact hk
    simpa only [gaussTameTestVector, δ, Subgroup.coe_one, Subgroup.coe_mk, one_mul,
      map_one, Units.val_one] using hmul 1 1 ⟨k, hk'⟩ g
  · intro m hm g
    rw [weight_of_mem D S hB ωStar hm]
    simpa only [gaussTameTestVector, δ, Subgroup.coe_one, Subgroup.coe_mk, mul_one] using
      hmul ⟨m, hm⟩ 1 1 g
  · intro b g
    let y := kpLocalUpperUnipotentLift D coefficient_pow (.inl v) b
    have hy : y ∈ kpLocalLiftedUnipotent D coefficient_pow (.inl v) := ⟨b, rfl⟩
    simpa only [gaussTameTestVector, δ, y, Subgroup.coe_one, Subgroup.coe_mk, mul_one,
      one_mul, map_one, Units.val_one] using hmul 1 ⟨y, hy⟩ 1 g

set_option maxHeartbeats 800000 in
/-- Combine the finite spherical and Kubota sections with prescribed infinite factors. -/
theorem exists_gaussWhittakerTestFamily [IsTotallyComplex K]
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    {ψ : AddChar (Adeles K) Circle} {X : K} {ε : rootsOfUnity n K →* ℂˣ}
    {χ : HeckeCharacter K} {σ : ℝ}
    (I : KPRankTwoGaussWhittakerInduction C S ψ X ε
      (fun v => localUpper D (.inl v)) (fun v => C.gaussWeylLift (.inl v)) χ σ)
    (Farch : ∀ p : NumberField.InfinitePlace K, E[.inr p] → ℂ) :
    letI := C.localTopology
    ∃ F : ∀ v : V, E[v] → ℂ,
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily I.levels
        (fun v => C.gaussWeylLift (.inl v.val)) F ∧
      (∀ p, F (.inr p) = Farch p) ∧
      (∀ v : FinitePlace K, F (.inl v) ≠ 0) ∧
      (∀ (v : FinitePlace K) (m : T (.inl v)) g,
        F (.inl v) (m * g) =
          (kpLocalSphericalCharacter D T hB I.omegaStar (.inl v) m : ℂ) * F (.inl v) g) ∧
      ∀ (v : FinitePlace K) (b : upperUnipotent 2 (placeCompletion K (.inl v))) g,
        F (.inl v) (kpLocalUpperUnipotentLift D coefficient_pow (.inl v) b * g) = F (.inl v) g := by
  let _ := C.localTopology
  have hL := I.isExtension.2
  choose fS hrightS honeS hsupportS htorusS hupperS using
    fun v : {v : FinitePlace K // v ∈ S} =>
      exists_kpKubotaTestSection D I.levels (fun v => localUpper D (.inl v))
        (fun v => C.gaussWeylLift (.inl v))
        (fun v x => (C.projection_gaussLocalUpper (.inl v) x).trans (Units.ext rfl))
        (fun v => C.projection_gaussWeylLift (.inl v)) I.kubota v
        (I.isUnit_one_add v) (I.principalUnitPower v) hB I.omegaStar hL
  let f (v : FinitePlace K) : E[.inl v] → ℂ :=
    if hv : v ∈ S then fS ⟨v, hv⟩ else C.gaussTameTestVector hB I.omegaStar v
  let F : ∀ v : V, E[v] → ℂ := Sum.rec f Farch
  have hS (v : {v : FinitePlace K // v ∈ S}) : F (.inl v.val) = fS v :=
    dite_eq_left v.property
  have hnot (v : FinitePlace K) (hv : v ∉ S) :
      F (.inl v) = C.gaussTameTestVector hB I.omegaStar v := dite_eq_right hv
  have hTame (v : FinitePlace K) (hv : v ∉ S) :=
    gaussTameTestVector_laws C hB I.omegaStar I.levels hL hv
  refine ⟨F, ⟨?_, ?_, ?_⟩, fun _ => rfl, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · rw [hS ⟨v, hv⟩]
      exact hrightS ⟨v, hv⟩
    · rw [hnot v hv]
      exact (hTame v hv).1
  · intro v hv
    rw [hnot v hv]
    exact (hTame v hv).2.1
  · intro v
    rw [hS v]
    refine ⟨C.projection_gaussWeylLift (.inl v.val), honeS v, ?_⟩
    intro g hg
    obtain ⟨m, hm, x, k, hk, h⟩ := hsupportS v g hg
    exact ⟨m, hm, _, C.gaussLocalUpper_mem_whittakerLocalUnipotent (.inl v.val) x, k, hk, h⟩
  · intro v hz
    by_cases hv : v ∈ S
    · have h := honeS ⟨v, hv⟩
      rw [← hS ⟨v, hv⟩, hz] at h
      exact zero_ne_one h
    · have h := (hTame v hv).2.1
      rw [← hnot v hv, hz] at h
      exact zero_ne_one h
  · intro v m g
    rw [← weight_of_mem D S hB I.omegaStar m.property]
    by_cases hv : v ∈ S
    · rw [hS ⟨v, hv⟩]
      exact htorusS ⟨v, hv⟩ m g m.property
    · rw [hnot v hv]
      exact (hTame v hv).2.2.1 m m.property g
  · intro v b g
    by_cases hv : v ∈ S
    · obtain ⟨x, hx⟩ := C.exists_localUpper_eq_kpLocalUpperUnipotentLift (.inl v) b
      rw [hS ⟨v, hv⟩, ← hx]
      exact hupperS ⟨v, hv⟩ x g
    · rw [hnot v hv]
      exact (hTame v hv).2.2.2 b g

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
