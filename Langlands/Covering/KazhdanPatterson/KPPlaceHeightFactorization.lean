import Langlands.Covering.KazhdanPatterson.KPFinitePlaceHeightProduct
import Langlands.Covering.KazhdanPatterson.KPPlaceSetReferenceIntegral
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetPlaces

/-!
# Factorization of the Iwasawa height by places

Restriction along an idempotent adele preserves the standard compact subgroup
if its finite part is integral. This permits height splitting along arbitrary
sets of places, including single archimedean places. A flat twist of a pure
tensor is then given by twisting each factor by the height of its local embedding.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet (realPlaceHom complexPlaceHom)
open Langlands.KazhdanPatterson.RestrictedProductCocycleData

attribute [local instance] trivialCoefficientAction

universe u w

section Idempotent

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

private theorem map_infinite_idempotentRestrict_eq_or_eq_one
    (E : Adeles K) (hE : E * E = E) (g : AdelicGL K r) {L : Type*} [Field L]
    (p : InfiniteAdeleRing K →+* L) :
    Matrix.GeneralLinearGroup.map p (AdelicGL.infinite K r (idempotentRestrict E hE g)) =
      Matrix.GeneralLinearGroup.map p (AdelicGL.infinite K r g) ∨
    Matrix.GeneralLinearGroup.map p (AdelicGL.infinite K r (idempotentRestrict E hE g)) = 1 := by
  have hp : IsIdempotentElem (p E.1) := by
    rw [IsIdempotentElem, ← map_mul]
    exact congrArg (fun a : Adeles K => p a.1) hE
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hp with he | he
  · right
    apply Units.ext
    apply Matrix.ext
    intro i j
    change p (((idempotentRestrict E hE g) i j).1) = (1 : Matrix (Fin r) (Fin r) L) i j
    rw [fst_idempotentRestrict_apply, map_add, map_mul, map_mul, map_sub, map_one, he,
      zero_mul, sub_zero, one_mul, zero_add]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · left
    apply Units.ext
    apply Matrix.ext
    intro i j
    change p (((idempotentRestrict E hE g) i j).1) = p (g i j).1
    rw [fst_idempotentRestrict_apply, map_add, map_mul, map_mul, map_sub, map_one, he,
      one_mul, sub_self, zero_mul, add_zero]

private theorem idempotentRestrict_mem_standardCompact_of_finite_integral
    (E : Adeles K) (hE : E * E = E) (hEf : E.2 ∈ FiniteAdelicGL.integralAdeles K)
    {g : AdelicGL K r} (hg : g ∈ standardCompact K r) :
    idempotentRestrict E hE g ∈ standardCompact K r := by
  rw [mem_standardCompact_iff, mem_standardInfiniteCompact_iff] at hg ⊢
  refine ⟨⟨fun v => ?_, fun v => ?_⟩,
    finite_idempotentRestrict_mem_standardIntegral E hE hEf hg.2⟩
  · change (Matrix.GeneralLinearGroup.map (realPlaceHom v)
      (AdelicGL.infinite K r (idempotentRestrict E hE g))).val ∈ Matrix.unitaryGroup (Fin r) ℝ
    rcases map_infinite_idempotentRestrict_eq_or_eq_one E hE g (realPlaceHom v) with h | h
    · rw [h]
      exact hg.1.1 v
    · rw [h]
      exact (Matrix.unitaryGroup (Fin r) ℝ).one_mem
  · change (Matrix.GeneralLinearGroup.map (complexPlaceHom v)
      (AdelicGL.infinite K r (idempotentRestrict E hE g))).val ∈ Matrix.unitaryGroup (Fin r) ℂ
    rcases map_infinite_idempotentRestrict_eq_or_eq_one E hE g (complexPlaceHom v) with h | h
    · rw [h]
      exact hg.1.2 v
    · rw [h]
      exact (Matrix.unitaryGroup (Fin r) ℂ).one_mem

private theorem iwasawaNorm_eq_mul_idempotentRestrict_of_finite_integral
    (E : Adeles K) (hE : E * E = E) (hEf : E.2 ∈ FiniteAdelicGL.integralAdeles K)
    (i : Fin r) (g : AdelicGL K r) :
    iwasawaNorm K r i g = iwasawaNorm K r i (idempotentRestrict E hE g) *
      iwasawaNorm K r i (idempotentRestrict (1 - E) (one_sub_idempotent hE) g) := by
  let R := idempotentRestrict E hE (n := r)
  let R' := idempotentRestrict (1 - E) (one_sub_idempotent hE) (n := r)
  have hEf' : (1 - E).2 ∈ FiniteAdelicGL.integralAdeles K :=
    (FiniteAdelicGL.integralAdeles K).sub_mem (one_mem _) hEf
  obtain ⟨b, k, rfl, hb, hk⟩ := exists_isStandardIwasawaFactorization K r g
  have hb₁ := idempotentRestrict_mem_upperTriangularSubgroup E hE hb
  have hb₂ := idempotentRestrict_mem_upperTriangularSubgroup (1 - E) (one_sub_idempotent hE) hb
  have hk₁ := idempotentRestrict_mem_standardCompact_of_finite_integral E hE hEf hk
  have hk₂ := idempotentRestrict_mem_standardCompact_of_finite_integral
    (1 - E) (one_sub_idempotent hE) hEf' hk
  change iwasawaNorm K r i (b * k) = iwasawaNorm K r i (R (b * k)) *
    iwasawaNorm K r i (R' (b * k))
  rw [map_mul, map_mul, iwasawaNorm_borel_mul_compact K r i ⟨b, hb⟩ ⟨k, hk⟩,
    iwasawaNorm_borel_mul_compact K r i ⟨R b, hb₁⟩ ⟨R k, hk₁⟩,
    iwasawaNorm_borel_mul_compact K r i ⟨R' b, hb₂⟩ ⟨R' k, hk₂⟩, ← map_mul]
  congr 1
  exact Subtype.ext (idempotentRestrict_mul_compl E hE b).symm

/-- The Borel height splits along restrictions to complementary idempotents with
integral finite parts. -/
theorem borelIwasawaHeightCharacter_eq_mul_idempotentRestrict_of_finite_integral
    (E : Adeles K) (hE : E * E = E) (hEf : E.2 ∈ FiniteAdelicGL.integralAdeles K)
    (ν : Fin r → ℂ) (g : AdelicGL K r) :
    borelIwasawaHeightCharacter ν g =
      borelIwasawaHeightCharacter ν (idempotentRestrict E hE g) *
        borelIwasawaHeightCharacter ν (idempotentRestrict (1 - E) (one_sub_idempotent hE) g) := by
  simp only [borelIwasawaHeightCharacter, ← Complex.exp_add, ← Finset.sum_add_distrib, ← add_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iwasawaNorm_eq_mul_idempotentRestrict_of_finite_integral E hE hEf i g,
    Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.mpr (Units.ne_zero _)) (NNReal.coe_ne_zero.mpr (Units.ne_zero _)),
    Complex.ofReal_add]

end Idempotent

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "p" => kpNumberFieldAdelicProjection D

/-- The image of a family of lifted level elements projects to the standard compact. -/
theorem kpNumberFieldAdelicProjection_coverMap_mem_standardCompact
    (x : D.RestrictedLocalCovers) (hx : ∀ v, x v ∈ D.liftedLevel v) :
    p (D.coverMap x) ∈ standardCompact K r := by
  let g := p (D.coverMap x)
  have hx' (v : V) := (D.mem_liftedLevel_iff v (x v)).mp (hx v)
  have hlin (v : V) := (hx' v).2
  refine (mem_standardCompact_iff K r g).2 ⟨?_, ?_⟩
  · have hinf : AdelicGL.infinite K r g = 1 := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      funext v
      have hv : (x (.inr v)).right = 1 := by
        have hv := hlin (.inr v)
        simpa [adelicTameLinearLevel, kpNumberFieldTamePlaces] using hv
      have he := kpAdelicGLEval_projection_coverMap D x (.inr v)
      rw [hv] at he
      have hij := congrArg (fun a : GeneralLinear r (placeCompletion K (.inr v)) => a i j) he
      change (g i j).1 v = (1 : Matrix (Fin r) (Fin r) (InfiniteAdeles K)) i j v
      change (g i j).1 v = (1 : Matrix (Fin r) (Fin r) (placeCompletion K (.inr v))) i j at hij
      rw [hij]
      by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl
    rw [hinf]
    exact one_mem _
  · apply finite_mem_standardIntegral_of_forall_kpAdelicGLEval
    intro v
    rw [kpAdelicGLEval_projection_coverMap]
    by_cases hv : (Sum.inl v : V) ∈ kpNumberFieldTamePlaces n
    · simpa only [adelicTameLinearLevel, ite_eq_left hv] using hlin (.inl v)
    · have h1 : (x (.inl v)).right = 1 := by
        simpa only [adelicTameLinearLevel, ite_eq_right hv, Subgroup.mem_bot] using hlin (.inl v)
      rw [h1]
      exact one_mem _

open Classical in
/-- The local height is the Borel Iwasawa height evaluated on the inclusion at one place. -/
def kpLocalEmbeddedIwasawaHeight (v : V) (ν : Fin r → ℂ) (z : (D.localCocycle v).Extension) :
    ℂ :=
  kpLocalHeightCharacter D ν v z

theorem kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel
    (v : V) (ν : Fin r → ℂ) {z : (D.localCocycle v).Extension} (hz : z ∈ D.liftedLevel v) :
    kpLocalEmbeddedIwasawaHeight D v ν z = 1 := by
  classical
  apply borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact
  apply kpNumberFieldAdelicProjection_coverMap_mem_standardCompact
  intro w
  rw [RestrictedProduct.mulSingleMonoidHom_apply]
  by_cases hw : w = v
  · subst w
    rwa [RestrictedProduct.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
    exact one_mem _

theorem kpLocalEmbeddedIwasawaHeight_mul_liftedLevel
    (v : V) (ν : Fin r → ℂ) (z : (D.localCocycle v).Extension)
    {k : (D.localCocycle v).Extension} (hk : k ∈ D.liftedLevel v) :
    kpLocalEmbeddedIwasawaHeight D v ν (z * k) = kpLocalEmbeddedIwasawaHeight D v ν z := by
  classical
  have hk' : p (D.localEmbedding v k) ∈ standardCompact K r := by
    apply kpNumberFieldAdelicProjection_coverMap_mem_standardCompact
    intro w
    rw [RestrictedProduct.mulSingleMonoidHom_apply]
    by_cases hw : w = v
    · subst w
      rwa [RestrictedProduct.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      exact one_mem _
  unfold kpLocalEmbeddedIwasawaHeight kpLocalHeightCharacter
  rw [map_mul, map_mul]
  simp only [borelIwasawaHeightCharacter]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [show iwasawaNorm K r i (p (D.localEmbedding v z) * p (D.localEmbedding v k)) =
      iwasawaNorm K r i (p (D.localEmbedding v z)) from
      iwasawaNorm_mul_right K r i _ ⟨_, hk'⟩]

private theorem borelIwasawaHeightCharacter_coverMap_restrictIn (ν : Fin r → ℂ)
    (x : D.RestrictedLocalCovers) (S : Finset V) :
    borelIwasawaHeightCharacter ν (p (D.coverMap (D.restrictIn (S : Set V) x))) =
      ∏ v ∈ S, kpLocalEmbeddedIwasawaHeight D v ν (x v) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have he : D.restrictIn (∅ : Set V) x = 1 := by
        apply RestrictedProduct.ext
        exact fun v => restrictIn_apply_of_notMem x (Set.notMem_empty v)
      rw [Finset.coe_empty, he, map_one, map_one, Finset.prod_empty]
      exact borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν (one_mem _)
  | insert v S hv hS =>
      let a := D.restrictIn (↑(insert v S) : Set V) x
      have hv' : D.restrictIn ({v} : Set V) a = RestrictedProduct.mulSingle D.liftedLevel v (x v) := by
        apply RestrictedProduct.ext
        intro w
        by_cases hw : w = v
        · subst w
          rw [restrictIn_apply_of_mem a (Set.mem_singleton v), RestrictedProduct.mulSingle_eq_same]
          exact restrictIn_apply_of_mem x (Finset.mem_insert_self _ _)
        · have hw' : w ∉ ({v} : Set V) := fun h => hw (Set.mem_singleton_iff.mp h)
          rw [restrictIn_apply_of_notMem a hw', RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      have hS' : D.restrictIn ({v} : Set V)ᶜ a = D.restrictIn (S : Set V) x := by
        apply RestrictedProduct.ext
        intro w
        by_cases hw : w = v
        · subst w
          rw [restrictIn_apply_of_notMem a (Set.notMem_compl_iff.mpr (Set.mem_singleton v)),
            restrictIn_apply_of_notMem x hv]
        · have hw' : w ∈ ({v} : Set V)ᶜ := fun h => hw (Set.mem_singleton_iff.mp h)
          rw [restrictIn_apply_of_mem a hw']
          by_cases hws : w ∈ S
          · rw [restrictIn_apply_of_mem x (Finset.mem_insert_of_mem hws),
              restrictIn_apply_of_mem x hws]
          · rw [restrictIn_apply_of_notMem x (fun h => (Finset.mem_insert.mp h).elim hw hws),
              restrictIn_apply_of_notMem x hws]
      have hsplit := borelIwasawaHeightCharacter_eq_mul_idempotentRestrict_of_finite_integral
        (kpPlaceSetIdempotent ({v} : Set V)) (kpPlaceSetIdempotent_mul_self _)
        (kpPlaceSetIdempotent_snd_mem _) ν (p (D.coverMap a))
      rw [← projection_coverMap_restrictIn D, ← projection_coverMap_restrictIn_compl D, hv', hS',
        hS] at hsplit
      rw [Finset.prod_insert hv]
      exact hsplit

/-- The adelic height of a restricted family is the finite product of the heights
of its local components embedded one at a time. -/
theorem borelIwasawaHeightCharacter_coverMap_eq_finprod (ν : Fin r → ℂ)
    (x : D.RestrictedLocalCovers) :
    borelIwasawaHeightCharacter ν (p (D.coverMap x)) =
      ∏ᶠ v, kpLocalEmbeddedIwasawaHeight D v ν (x v) := by
  classical
  have hfin := Filter.eventually_cofinite.mp x.eventually
  let S := hfin.toFinset
  have hx : ∀ v ∉ S, x v ∈ D.liftedLevel v :=
    fun v hv => by_contra fun h => hv (hfin.mem_toFinset.mpr h)
  have hs : ∀ v, D.restrictIn (S : Set V)ᶜ x v ∈ D.liftedLevel v := by
    intro v
    by_cases hv : v ∈ S
    · rw [restrictIn_apply_of_notMem x (Set.notMem_compl_iff.mpr hv)]
      exact one_mem _
    · rw [restrictIn_apply_of_mem x (Set.mem_compl hv)]
      exact hx v hv
  have h1 := borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν
    (kpNumberFieldAdelicProjection_coverMap_mem_standardCompact D _ hs)
  have hsplit := borelIwasawaHeightCharacter_eq_mul_idempotentRestrict_of_finite_integral
    (kpPlaceSetIdempotent (S : Set V)) (kpPlaceSetIdempotent_mul_self _)
    (kpPlaceSetIdempotent_snd_mem _) ν (p (D.coverMap x))
  rw [← projection_coverMap_restrictIn D, ← projection_coverMap_restrictIn_compl D, h1, mul_one,
    borelIwasawaHeightCharacter_coverMap_restrictIn] at hsplit
  rw [hsplit, finprod_eq_prod_of_mulSupport_subset (s := S)]
  exact fun v hv => by_contra fun h =>
    hv (kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D v ν (hx v h))

/-- The adelic flat deformation of a pure tensor is the product of the local
functions multiplied by the corresponding local heights. -/
theorem flatBorelFamily_coverMap_eq_finprod (ν : Fin r → ℂ)
    {f : D.cocycle.Extension → ℂ} (F : ∀ v, (D.localCocycle v).Extension → ℂ)
    {S : Set V} (hS : S.Finite) (hF : ∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1)
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v))
    (x : D.RestrictedLocalCovers) :
    flatBorelFamily p f ν (D.coverMap x) =
      ∏ᶠ v, kpLocalEmbeddedIwasawaHeight D v ν (x v) * F v (x v) := by
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, hf,
    borelIwasawaHeightCharacter_coverMap_eq_finprod]
  exact (finprod_mul_distrib
    (finite_mulSupport_of_eq_one_off _ Set.finite_empty
      (fun v _ _ hk => kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D v ν hk) x)
    (finite_mulSupport_of_eq_one_off F hS hF x)).symm

end Cover

end Langlands.KazhdanPatterson
