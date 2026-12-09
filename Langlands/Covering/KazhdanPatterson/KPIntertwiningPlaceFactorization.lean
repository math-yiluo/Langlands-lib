import Langlands.Covering.KazhdanPatterson.KPIntertwiningPlaceSplit

/-! # Factoring the standard intertwining integrand by a set of places -/

noncomputable section

set_option autoImplicit false

open NumberField Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

namespace Langlands.KazhdanPatterson

universe u v

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension
local notation "Y(" w ")" => (permutationInversions r w⁻¹ → Adeles K)

private theorem flatBorelFamily_coverMap_eq_mul_of_placeFactorization
    (S : Finset V) (hS : ∀ v : NumberField.InfinitePlace K, (Sum.inr v : V) ∈ S)
    (f : E → ℂ) (φ : (∀ v : S, (D.localCocycle v.1).Extension) → ℂ)
    (F : ∀ v, (D.localCocycle v).Extension → ℂ) (hF : ∀ v ∉ S, F v 1 = 1)
    (hf : ∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      φ (fun v => z v.1) * ∏ᶠ v : {v // v ∉ S}, F v.1 (z v.1))
    (ν : Fin r → ℂ) (z : D.RestrictedLocalCovers) :
    flatBorelFamily p f ν (D.coverMap z) =
      flatBorelFamily p f ν (D.coverMap (D.restrictIn (S : Set V) z)) *
        (borelIwasawaHeightCharacter ν (p (D.coverMap (D.restrictIn (S : Set V)ᶜ z))) *
          ∏ᶠ v : {v // v ∉ S}, F v.1 (D.restrictIn (S : Set V)ᶜ z v.1)) := by
  have hφ : φ (fun v => D.restrictIn (S : Set V) z v.1) = φ (fun v => z v.1) :=
    congrArg φ (funext fun v => RestrictedProductCocycleData.restrictIn_apply_of_mem z v.2)
  have hunit : ∀ v : {v // v ∉ S}, F v.1 (D.restrictIn (S : Set V) z v.1) = 1 := by
    intro v
    rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem z v.2, hF v.1 v.2]
  have hprod :
      (∏ᶠ v : {v // v ∉ S}, F v.1 (D.restrictIn (S : Set V)ᶜ z v.1)) =
        ∏ᶠ v : {v // v ∉ S}, F v.1 (z v.1) := by
    refine finprod_congr fun v => ?_
    rw [RestrictedProductCocycleData.restrictIn_apply_of_mem z v.2]
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, flatBorelFamily_eq_borelIwasawaHeightCharacter,
    borelIwasawaHeightCharacter_projection_coverMap_eq_mul D (S := (S : Set V)) hS ν z,
    hf z, hf (D.restrictIn (S : Set V) z), hφ, hprod]
  simp_rw [hunit, finprod_one, mul_one]
  ac_rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in Filter.cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- For a function factored into a joint term on a finite set of places and normalized
factors elsewhere, the standard intertwining integrand of its flat deformation splits
along the same set. The unipotent coordinates split by the place idempotent. -/
def KPIntertwiningPlaceFactorizationStatement : Prop :=
  letI := D.adelicTopology
  ∀ (S : Finset V), (∀ v : NumberField.InfinitePlace K, (Sum.inr v : V) ∈ S) →
    ∀ (f : E → ℂ) (φ : (∀ v : S, (D.localCocycle v.1).Extension) → ℂ)
      (F : ∀ v, (D.localCocycle v).Extension → ℂ),
    (∀ v ∉ S, F v 1 = 1) →
    (∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      φ (fun v => z v.1) * ∏ᶠ v : {v // v ∉ S}, F v.1 (z v.1)) →
    ∀ (ν : Fin r → ℂ) (w : Equiv.Perm (Fin r)) (a x : D.RestrictedLocalCovers),
    D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
    ∀ y : Y(w),
      let S₀ := (S : Set V)
      let z₁ := D.restrictIn S₀ a *
        kpIntertwiningUnipotentFamily D hA w (kpPlaceSetIdempotent S₀ • y) *
        D.restrictIn S₀ x
      let z₂ := D.restrictIn S₀ᶜ a *
        kpIntertwiningUnipotentFamily D hA w (y - kpPlaceSetIdempotent S₀ • y) *
        D.restrictIn S₀ᶜ x
      borelIntertwiningIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) w
        (flatBorelFamily p f ν) (D.coverMap x) y =
      flatBorelFamily p f ν (D.coverMap z₁) *
        (borelIwasawaHeightCharacter ν (p (D.coverMap z₂)) *
          ∏ᶠ v : {v // v ∉ S}, F v.1 (z₂ v.1))

theorem kpIntertwiningPlaceFactorization :
    KPIntertwiningPlaceFactorizationStatement D hA hOpen hπ σ hσ := by
  let := D.adelicTopology
  intro S hS f φ F hF hf ν w a x ha y
  rw [borelIntertwiningIntegrand,
    borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ, ← ha,
    ← show D.coverMap (kpIntertwiningUnipotentFamily D hA w y) =
      D.coverMap (kpUnipotentLocalFamily D hA
        (borelMatrixUpperUnipotent (weylInversionMatrix w y))) from rfl, ← map_mul, ← map_mul,
    flatBorelFamily_coverMap_eq_mul_of_placeFactorization D S hS f φ F hF hf ν]
  simp only [map_mul,
    restrictIn_compl_kpIntertwiningUnipotentFamily D hA w (S : Set V) y,
    restrictIn_kpIntertwiningUnipotentFamily D hA w (S : Set V) y, sub_smul, one_smul]

end Langlands.KazhdanPatterson
