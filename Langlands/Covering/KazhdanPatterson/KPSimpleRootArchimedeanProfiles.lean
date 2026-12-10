import Langlands.Covering.KazhdanPatterson.KPSimpleRootPlaceArguments
import Langlands.Covering.KazhdanPatterson.KPIntertwiningSeparatedKernels
import Langlands.Global.ArchimedeanPlaceHaar

/-! # Placewise factorization of the archimedean simple-root argument -/

noncomputable section

open Filter NumberField Set
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "S" => kpArchimedeanPlaces K

/-- The infinite place underlying a real or complex index in mixed coordinates. -/
def kpInfinitePlaceOfIndex (v : ArchimedeanPlaceIndex K) : NumberField.InfinitePlace K :=
  Sum.elim Subtype.val Subtype.val v

omit [NumberField K] in
/-- Distinct mixed-coordinate factors correspond to distinct places. -/
theorem kpInfinitePlaceOfIndex_injective :
    Function.Injective (kpInfinitePlaceOfIndex (K := K)) := by
  intro v w h
  cases v with
  | inl v =>
    cases w with
    | inl w => exact congrArg Sum.inl (Subtype.ext h)
    | inr w => exact (InfinitePlace.ne_of_isReal_isComplex v.property w.property h).elim
  | inr v =>
    cases w with
    | inl w => exact (InfinitePlace.ne_of_isReal_isComplex w.property v.property h.symm).elim
    | inr w => exact congrArg Sum.inr (Subtype.ext h)

omit [NumberField K] in
private theorem kpInfinitePlaceOfIndex_surjective :
    Function.Surjective (kpInfinitePlaceOfIndex (K := K)) := by
  intro v
  rcases v.isReal_or_isComplex with hv | hv
  · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
  · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩

omit [NeZero n] in
private theorem restrictIn_eq_list_prod (z : D.RestrictedLocalCovers) (l : List V)
    (hl : l.Nodup) :
    D.restrictIn {v | v ∈ l} z =
      (l.map (fun v => D.restrictIn {v} z)).prod := by
  induction l with
  | nil =>
    apply RestrictedProduct.ext
    intro v
    exact RestrictedProductCocycleData.restrictIn_apply_of_notMem z (List.not_mem_nil (a := v))
  | cons w l ih =>
    have h := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ← ih h.2]
    apply RestrictedProduct.ext
    intro v
    change D.restrictIn {q | q ∈ w :: l} z v =
      D.restrictIn {w} z v * D.restrictIn {q | q ∈ l} z v
    by_cases hv : v = w
    · subst v
      rw [RestrictedProductCocycleData.restrictIn_apply_of_mem z (show w ∈ {q | q ∈ w :: l}
            from List.mem_cons_self ..),
        RestrictedProductCocycleData.restrictIn_apply_of_mem z (mem_singleton _),
        RestrictedProductCocycleData.restrictIn_apply_of_notMem z h.1, mul_one]
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem z
        (show v ∉ ({w} : Set V) from hv), one_mul]
      by_cases hm : v ∈ l
      · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem z (show v ∈ {q | q ∈ w :: l}
              from List.mem_cons_of_mem _ hm),
          RestrictedProductCocycleData.restrictIn_apply_of_mem z hm]
      · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem z
              (show v ∉ {q | q ∈ w :: l} from fun h' => (List.mem_cons.mp h').elim hv hm),
          RestrictedProductCocycleData.restrictIn_apply_of_notMem z hm]

omit [NeZero n] in
/-- Restricting to the infinite places is the ordered product of the singleton
restrictions in mixed coordinates. -/
theorem coverMap_restrictIn_archimedean_eq_list_prod (z : D.RestrictedLocalCovers) :
    D.coverMap (D.restrictIn S z) =
      ((Finset.univ.toList : List (ArchimedeanPlaceIndex K)).map
        (fun v => D.coverMap (D.restrictIn {Sum.inr (kpInfinitePlaceOfIndex v)} z))).prod := by
  let j : ArchimedeanPlaceIndex K → V := fun v => Sum.inr (kpInfinitePlaceOfIndex v)
  let l := (Finset.univ.toList : List (ArchimedeanPlaceIndex K)).map j
  have hl : l.Nodup := Finset.nodup_toList _ |>.map
    (Sum.inr_injective.comp kpInfinitePlaceOfIndex_injective)
  have hs : {v | v ∈ l} = S := by
    ext v
    simp only [mem_ofPred_eq, l, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      kpArchimedeanPlaces, mem_range]
    refine ⟨fun ⟨w, hw⟩ => ⟨kpInfinitePlaceOfIndex w, hw⟩, fun ⟨w, hw⟩ => ?_⟩
    obtain ⟨i, hi⟩ := kpInfinitePlaceOfIndex_surjective w
    exact ⟨i, (congrArg Sum.inr hi).trans hw⟩
  simp only [← hs, restrictIn_eq_list_prod D z l hl, map_list_prod, l, List.map_map,
    Function.comp_def, j]

variable {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel K 𝕜)

private theorem kpPlaceSetIdempotent_mul_eq_rootAdele (x : InfiniteAdeles K) :
    let y : Adeles K := (x, 0)
    kpPlaceSetIdempotent ({Sum.inr P.place} : Set V) * y =
      P.rootAdele (P.ringEquiv (x P.place)) := by
  dsimp only
  apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
  apply RestrictedProduct.ext
  intro v
  change kpAdeleEval v (_ * _) = kpAdeleEval v _
  rw [map_mul]
  rcases v with v | v
  · rw [kpAdeleEval_kpPlaceSetIdempotent_of_notMem (show (Sum.inl v : V) ∉
        ({Sum.inr P.place} : Set V) by simp), zero_mul]
    change 0 = (finitePlaceCompletionRingEquiv v).symm 0
    rw [map_zero]
  · by_cases hv : v = P.place
    · subst v
      rw [kpAdeleEval_kpPlaceSetIdempotent_of_mem (mem_singleton _), one_mul]
      change x P.place = Pi.single P.place (P.ringEquiv.symm (P.ringEquiv (x P.place))) P.place
      rw [Pi.single_eq_same, RingEquiv.symm_apply_apply]
    · rw [kpAdeleEval_kpPlaceSetIdempotent_of_notMem (show (Sum.inr v : V) ∉
          ({Sum.inr P.place} : Set V) from fun h => hv (Sum.inr.inj h)), zero_mul]
      exact (Pi.single_eq_of_ne hv _).symm

variable {k k' : Fin r} (hk : k.val + 1 = k'.val) (hA : ∀ a : A, a ^ n = 1)

local notation "s" => simpleReflection k k'
local notation "Roots" => permutationInversions r s⁻¹
local notation "root" => simpleReflectionInversionIndex hk

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- At one infinite place the simple-root argument uses the place Weyl lift and
one canonical transvection with the local additive coordinate. -/
theorem coverMap_restrictIn_simpleRoot_argument
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (a : D.RestrictedLocalCovers) (x : Roots → InfiniteAdeles K) (hkk' : k ≠ k') :
    D.coverMap (D.restrictIn {Sum.inr P.place}
      (a * kpIntertwiningUnipotentFamily D hA s (fun i => (x i, 0)))) =
      kpInfinitePlaceWeylLift D a P.place * kpAdelicTransvectionLift D hkk'
        (P.rootAdele (P.ringEquiv (x root P.place))) := by
  rw [map_mul, map_mul, restrictIn_kpIntertwiningUnipotentFamily,
    coverMap_kpIntertwiningUnipotentFamily_simpleRoot D hk hA hOpen hπ σ hσ]
  exact congrArg (fun y : Adeles K => kpInfinitePlaceWeylLift D a P.place *
    kpAdelicTransvectionLift D hkk' y) (kpPlaceSetIdempotent_mul_eq_rootAdele P (x root))

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- The archimedean argument at a simple reflection is the product of the
singleton arguments followed by the archimedean part of the right translate. -/
theorem kpArchimedeanIntertwiningArgument_simpleRoot_eq_list_prod
    (a b : D.RestrictedLocalCovers) (x : Roots → InfiniteAdeles K) :
    (kpArchimedeanIntertwiningArgument D hA s a b x).val =
      ((Finset.univ.toList : List (ArchimedeanPlaceIndex K)).map
        (fun v => D.coverMap (D.restrictIn {Sum.inr (kpInfinitePlaceOfIndex v)}
          (a * kpIntertwiningUnipotentFamily D hA s (fun i => (x i, 0)))))).prod *
        D.coverMap (D.restrictIn S b) := by
  change D.coverMap (D.restrictIn S
    ((a * kpIntertwiningUnipotentFamily D hA s (fun i => (x i, 0))) * b)) = _
  rw [map_mul, map_mul, coverMap_restrictIn_archimedean_eq_list_prod D
    (a * kpIntertwiningUnipotentFamily D hA s (fun i => (x i, 0)))]

end Langlands.KazhdanPatterson
