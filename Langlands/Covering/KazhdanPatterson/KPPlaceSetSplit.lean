import Langlands.Global.AdelicGLIdempotentSplit
import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Covering.KazhdanPatterson.PlaceSetRestriction

/-!
# Splitting along a set of places

For a set `S` of places of a number field `K`, the idempotent adele `1_S` (`kpPlaceSetIdempotent`)
splits an adelic matrix `g` into its restrictions `R_S g = 1_S • g + (1 - 1_S) • 1` and
`R^S g = (1 - 1_S) • g + 1_S • 1` (`idempotentRestrict`), the matrices equal to `g` at the places
of `S` (respectively outside `S`) and to `1` at the other places. This file proves:

* the local matrices of `R_S g` and `R^S g`;
* on the number field cover, the projection of the restriction `restrictIn S x` of a family of
  local cover elements is `R_S` of the projection of the family, and likewise outside `S`;
* when `S` contains the archimedean places, the Borel height character of the Iwasawa
  decomposition is the product of its values at `R_S g` and `R^S g`, and it is `1` on the standard
  maximal compact subgroup.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

section Idempotent

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

open Classical in
/-- The family of components of `1_S`: `1` at the places of `S` and `0` at the other places. -/
def kpPlaceSetIndicator (S : Set V) : KPNumberFieldRestrictedAdeles (K := K) :=
  ⟨fun v => if v ∈ S then 1 else 0, Filter.Eventually.of_forall fun v => by
    show (if v ∈ S then (1 : F v) else 0) ∈ (O v : Set (F v))
    split_ifs
    · exact (O v).one_mem
    · exact (O v).zero_mem⟩

/-- The idempotent adele `1_S`, equal to `1` at the places of `S` and to `0` at the other
places. -/
def kpPlaceSetIdempotent (S : Set V) : Adeles K :=
  kpNumberFieldAdeleEquiv (kpPlaceSetIndicator S)

theorem kpAdeleEval_kpPlaceSetIdempotent_of_mem {S : Set V} {v : V} (hv : v ∈ S) :
    kpAdeleEval v (kpPlaceSetIdempotent S) = 1 := by
  classical
  unfold kpAdeleEval kpPlaceSetIdempotent
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  exact ite_eq_left_iff.mpr fun h => (h hv).elim

theorem kpAdeleEval_kpPlaceSetIdempotent_of_notMem {S : Set V} {v : V} (hv : v ∉ S) :
    kpAdeleEval v (kpPlaceSetIdempotent S) = 0 := by
  classical
  unfold kpAdeleEval kpPlaceSetIdempotent
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  exact ite_eq_right_iff.mpr fun h => (hv h).elim

theorem kpPlaceSetIdempotent_mul_self (S : Set V) :
    kpPlaceSetIdempotent S * kpPlaceSetIdempotent S = kpPlaceSetIdempotent S := by
  classical
  unfold kpPlaceSetIdempotent
  rw [← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro v
  change (if v ∈ S then (1 : F v) else 0) * (if v ∈ S then 1 else 0) = if v ∈ S then 1 else 0
  split_ifs <;> simp

/-- The archimedean part of `1_S` is `1` when `S` contains the archimedean places. -/
theorem kpPlaceSetIdempotent_fst {S : Set V}
    (hS : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S) :
    (kpPlaceSetIdempotent S).1 = 1 := by
  classical
  funext w
  exact ite_eq_left_iff.mpr fun h => (h (hS w)).elim

/-- The finite part of `1_S` is integral. -/
theorem kpPlaceSetIdempotent_snd_mem (S : Set V) :
    (kpPlaceSetIdempotent S).2 ∈ FiniteAdelicGL.integralAdeles K := by
  intro v
  have h : (kpPlaceSetIdempotent S).2 v * (kpPlaceSetIdempotent S).2 v =
      (kpPlaceSetIdempotent S).2 v :=
    congrArg (fun a : Adeles K => a.2 v) (kpPlaceSetIdempotent_mul_self S)
  rcases (IsIdempotentElem.iff_eq_zero_or_one.mp h) with h0 | h1
  · rw [h0]
    exact (v.adicCompletionIntegers K).zero_mem
  · rw [h1]
    exact (v.adicCompletionIntegers K).one_mem

theorem kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_mem {S : Set V} {v : V} (hv : v ∈ S) :
    kpAdeleEval v (1 - kpPlaceSetIdempotent S) = 0 := by
  rw [map_sub, map_one, kpAdeleEval_kpPlaceSetIdempotent_of_mem hv, sub_self]

theorem kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_notMem {S : Set V} {v : V} (hv : v ∉ S) :
    kpAdeleEval v (1 - kpPlaceSetIdempotent S) = 1 := by
  rw [map_sub, map_one, kpAdeleEval_kpPlaceSetIdempotent_of_notMem hv, sub_zero]

variable {r : ℕ}

private theorem kpAdeleEval_one_apply (v : V) (i j : Fin r) :
    kpAdeleEval v ((1 : Matrix (Fin r) (Fin r) (Adeles K)) i j) =
      (1 : Matrix (Fin r) (Fin r) (F v)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- At a place where the idempotent `E` is `1`, the restriction along `E` has the local matrix of
`g`. -/
theorem kpAdelicGLEval_idempotentRestrict_of_eval_eq_one {E : Adeles K} (hE : E * E = E) {v : V}
    (hv : kpAdeleEval v E = 1) (g : AdelicGL K r) :
    kpAdelicGLEval r v (idempotentRestrict E hE g) = kpAdelicGLEval r v g := by
  apply Units.ext
  ext i j
  rw [kpAdelicGLEval_apply_val, kpAdelicGLEval_apply_val, idempotentRestrict_apply, map_add,
    map_mul, map_mul, map_sub, map_one, hv, sub_self, zero_mul, add_zero, one_mul]

/-- At a place where the idempotent `E` is `0`, the restriction along `E` has local matrix `1`. -/
theorem kpAdelicGLEval_idempotentRestrict_of_eval_eq_zero {E : Adeles K} (hE : E * E = E) {v : V}
    (hv : kpAdeleEval v E = 0) (g : AdelicGL K r) :
    kpAdelicGLEval r v (idempotentRestrict E hE g) = 1 := by
  apply Units.ext
  ext i j
  rw [kpAdelicGLEval_apply_val, idempotentRestrict_apply, map_add, map_mul, map_mul, map_sub,
    map_one, hv, zero_mul, zero_add, sub_zero, one_mul, kpAdeleEval_one_apply, Units.val_one]

end Idempotent

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K

/-- The local matrix at `v` of the projection of the image of a family is the projection of its
component at `v`. -/
theorem kpAdelicGLEval_projection_coverMap (x : D.RestrictedLocalCovers) (v : V) :
    kpAdelicGLEval r v (kpNumberFieldAdelicProjection D (D.coverMap x)) = (x v).right := by
  rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  rfl

/-- The projection of the restriction of a family to `S` is the restriction along `1_S` of the
projection of the family. -/
theorem projection_coverMap_restrictIn (S : Set V) (x : D.RestrictedLocalCovers) :
    kpNumberFieldAdelicProjection D (D.coverMap (D.restrictIn S x)) =
      idempotentRestrict (kpPlaceSetIdempotent S) (kpPlaceSetIdempotent_mul_self S)
        (kpNumberFieldAdelicProjection D (D.coverMap x)) := by
  apply kpAdelicGL_ext
  intro v
  rw [kpAdelicGLEval_projection_coverMap]
  by_cases hv : v ∈ S
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem x hv,
      kpAdelicGLEval_idempotentRestrict_of_eval_eq_one _ (kpAdeleEval_kpPlaceSetIdempotent_of_mem hv),
      kpAdelicGLEval_projection_coverMap]
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem x hv,
      kpAdelicGLEval_idempotentRestrict_of_eval_eq_zero _
        (kpAdeleEval_kpPlaceSetIdempotent_of_notMem hv)]
    rfl

/-- The projection of the restriction of a family to the complement of `S` is the restriction
along `1 - 1_S` of the projection of the family. -/
theorem projection_coverMap_restrictIn_compl (S : Set V) (x : D.RestrictedLocalCovers) :
    kpNumberFieldAdelicProjection D (D.coverMap (D.restrictIn Sᶜ x)) =
      idempotentRestrict (1 - kpPlaceSetIdempotent S)
        (one_sub_idempotent (kpPlaceSetIdempotent_mul_self S))
        (kpNumberFieldAdelicProjection D (D.coverMap x)) := by
  apply kpAdelicGL_ext
  intro v
  rw [kpAdelicGLEval_projection_coverMap]
  by_cases hv : v ∈ S
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem x (Set.notMem_compl_iff.mpr hv),
      kpAdelicGLEval_idempotentRestrict_of_eval_eq_zero _
        (kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_mem hv)]
    rfl
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem x (Set.mem_compl hv),
      kpAdelicGLEval_idempotentRestrict_of_eval_eq_one _
        (kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_notMem hv),
      kpAdelicGLEval_projection_coverMap]

end Cover

section Height

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "V" => KTheory.NumberFieldPlace K

/-- The Borel height character of the Iwasawa decomposition is the product of its values at the
restrictions along an idempotent adele `E` with archimedean part `1` and integral finite part and
along `1 - E`. -/
theorem borelIwasawaHeightCharacter_eq_mul_idempotentRestrict (E : Adeles K) (hE : E * E = E)
    (hE₁ : E.1 = 1) (hE₂ : E.2 ∈ FiniteAdelicGL.integralAdeles K) (ν : Fin r → ℂ)
    (g : AdelicGL K r) :
    borelIwasawaHeightCharacter ν g =
      borelIwasawaHeightCharacter ν (idempotentRestrict E hE g) *
        borelIwasawaHeightCharacter ν (idempotentRestrict (1 - E) (one_sub_idempotent hE) g) := by
  simp only [borelIwasawaHeightCharacter, ← Complex.exp_add, ← Finset.sum_add_distrib, ← add_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iwasawaNorm_eq_mul_idempotentRestrict E hE hE₁ hE₂ i g, Units.val_mul, NNReal.coe_mul,
    Real.log_mul (NNReal.coe_ne_zero.mpr (Units.ne_zero _))
      (NNReal.coe_ne_zero.mpr (Units.ne_zero _)), Complex.ofReal_add]

/-- The Borel height character of the Iwasawa decomposition is `1` on the standard maximal compact
subgroup. -/
theorem borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact (ν : Fin r → ℂ)
    {k : AdelicGL K r} (hk : k ∈ standardCompact K r) :
    borelIwasawaHeightCharacter ν k = 1 := by
  have h (i : Fin r) : iwasawaNorm K r i k = 1 := by
    have h₁ := iwasawaNorm_borel_mul_compact K r i 1 ⟨k, hk⟩
    rwa [OneMemClass.coe_one, one_mul, map_one] at h₁
  simp [borelIwasawaHeightCharacter, h]

/-- The Borel height character of the Iwasawa decomposition splits along `1_S` when `S` contains
the archimedean places. -/
theorem borelIwasawaHeightCharacter_eq_mul_kpPlaceSetIdempotent {S : Set V}
    (hS : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S) (ν : Fin r → ℂ)
    (g : AdelicGL K r) :
    borelIwasawaHeightCharacter ν g =
      borelIwasawaHeightCharacter ν
          (idempotentRestrict (kpPlaceSetIdempotent S) (kpPlaceSetIdempotent_mul_self S) g) *
        borelIwasawaHeightCharacter ν (idempotentRestrict (1 - kpPlaceSetIdempotent S)
          (one_sub_idempotent (kpPlaceSetIdempotent_mul_self S)) g) :=
  borelIwasawaHeightCharacter_eq_mul_idempotentRestrict _ _ (kpPlaceSetIdempotent_fst hS)
    (kpPlaceSetIdempotent_snd_mem S) ν g

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- On the number field cover, the Borel height of the image of a family is the product of the
heights of the images of its restrictions to `S` and to the complement of `S`, when `S` contains
the archimedean places. -/
theorem borelIwasawaHeightCharacter_projection_coverMap_eq_mul {S : Set V}
    (hS : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S) (ν : Fin r → ℂ)
    (x : D.RestrictedLocalCovers) :
    borelIwasawaHeightCharacter ν (kpNumberFieldAdelicProjection D (D.coverMap x)) =
      borelIwasawaHeightCharacter ν (kpNumberFieldAdelicProjection D (D.coverMap (D.restrictIn S x))) *
        borelIwasawaHeightCharacter ν
          (kpNumberFieldAdelicProjection D (D.coverMap (D.restrictIn Sᶜ x))) := by
  rw [projection_coverMap_restrictIn, projection_coverMap_restrictIn_compl]
  exact borelIwasawaHeightCharacter_eq_mul_kpPlaceSetIdempotent hS ν _

end Height

end Langlands.KazhdanPatterson
