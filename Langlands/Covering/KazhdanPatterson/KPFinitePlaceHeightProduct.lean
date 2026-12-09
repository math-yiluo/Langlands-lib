import Langlands.Covering.KazhdanPatterson.KPPlaceSetReferenceIntegral

/-! # The finite-place part of the adelic Iwasawa height -/

noncomputable section

set_option autoImplicit false

open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open scoped Classical RestrictedProduct

namespace Langlands.KazhdanPatterson

universe u v

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "p" => kpNumberFieldAdelicProjection D

/-- The factor in the adelic Borel height contributed by a lift at one place. -/
def kpLocalHeightCharacter (ν : Fin r → ℂ) (q : V) (x : (D.localCocycle q).Extension) : ℂ :=
  borelIwasawaHeightCharacter ν (p (D.localEmbedding q x))

omit [NeZero n] in
private theorem restrictIn_restrictIn_inter (S T : Set V) (x : D.RestrictedLocalCovers) :
    D.restrictIn S (D.restrictIn T x) = D.restrictIn (S ∩ T) x := by
  apply RestrictedProduct.ext
  intro q
  by_cases hS : q ∈ S
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ hS]
    by_cases hT : q ∈ T
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ hT,
        RestrictedProductCocycleData.restrictIn_apply_of_mem _
          (show q ∈ S ∩ T from ⟨hS, hT⟩)]
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _ hT,
        RestrictedProductCocycleData.restrictIn_apply_of_notMem _
          (show q ∉ S ∩ T from fun h => hT h.2)]
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _ hS,
      RestrictedProductCocycleData.restrictIn_apply_of_notMem _
        (show q ∉ S ∩ T from fun h => hS h.1)]

omit [NeZero n] in
private theorem coverMap_restrictIn_singleton (q : V) (x : D.RestrictedLocalCovers) :
    D.coverMap (D.restrictIn ({q} : Set V) x) = D.localEmbedding q (x q) := by
  change D.coverMap (D.restrictIn ({q} : Set V) x) =
    D.coverMap (RestrictedProduct.mulSingle D.liftedLevel q (x q))
  congr 1
  apply RestrictedProduct.ext
  intro w
  by_cases hw : w = q
  · subst w
    rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ (Set.mem_singleton q),
      RestrictedProduct.mulSingle_eq_same]
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _
        (show w ∉ ({q} : Set V) from fun h => hw (Set.mem_singleton_iff.mp h)),
      RestrictedProduct.mulSingle_eq_of_ne _ _ hw]

/-- A lift in a tame integral level contributes the trivial height factor. -/
theorem kpLocalHeightCharacter_eq_one_of_mem_level {S : Finset V}
    (hSt : ∀ q ∉ S, q ∈ kpNumberFieldTamePlaces n)
    (hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S)
    (ν : Fin r → ℂ) (q : V) (hq : q ∉ S) {k : (D.localCocycle q).Extension}
    (hk : k ∈ D.liftedLevel q) : kpLocalHeightCharacter D ν q k = 1 := by
  let x := RestrictedProduct.mulSingle D.liftedLevel q k
  have hx (w : V) (_ : w ∉ S) : x w ∈ D.liftedLevel w := by
    by_cases hw : w = q
    · subst w
      simpa only [x, RestrictedProduct.mulSingle_eq_same] using hk
    · simp [x, RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
  have hres : D.restrictIn (S : Set V)ᶜ x = x := by
    apply RestrictedProduct.ext
    intro w
    by_cases hw : w ∈ S
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem x
        (Set.notMem_compl_iff.mpr hw), show x w = 1 from
          RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h => hq (h ▸ hw))]
    · exact RestrictedProductCocycleData.restrictIn_apply_of_mem x hw
  change borelIwasawaHeightCharacter ν (p (D.coverMap x)) = 1
  simpa only [hres] using
    borelIwasawaHeightCharacter_coverMap_restrictIn_compl_eq_one D hSt hSinf ν x hx

private theorem height_restrictIn_eq_prod (ν : Fin r → ℂ) (x : D.RestrictedLocalCovers)
    (B : Finset V) (hB : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∉ B) :
    borelIwasawaHeightCharacter ν (p (D.coverMap (D.restrictIn (B : Set V) x))) =
      ∏ q ∈ B, kpLocalHeightCharacter D ν q (x q) := by
  induction B using Finset.induction_on with
  | empty =>
    have hx : D.restrictIn (∅ : Set V) x = 1 := by
      apply RestrictedProduct.ext
      intro q
      exact RestrictedProductCocycleData.restrictIn_apply_of_notMem x (Set.notMem_empty q)
    rw [Finset.coe_empty, hx, map_one, map_one, Finset.prod_empty]
    exact borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν (one_mem _)
  | @insert q B hq ih =>
    have hqarch (w : NumberField.InfinitePlace K) : (Sum.inr w : V) ∈ ({q} : Set V)ᶜ := by
      intro h
      rw [Set.mem_singleton_iff] at h
      exact hB w (h ▸ Finset.mem_insert_self q B)
    have hrest : ({q} : Set V)ᶜ ∩ (↑(insert q B) : Set V) = (B : Set V) := by
      ext w
      by_cases hw : w = q
      · subst w
        simp [hq]
      · simp [hw]
    have hsingle : ({q} : Set V) ∩ (↑(insert q B) : Set V) = ({q} : Set V) := by
      ext w
      by_cases hw : w = q
      · subst w
        simp
      · simp [hw]
    rw [borelIwasawaHeightCharacter_projection_coverMap_eq_mul D hqarch ν, compl_compl,
      restrictIn_restrictIn_inter, restrictIn_restrictIn_inter, hrest, hsingle,
      coverMap_restrictIn_singleton, ih (fun w hw => hB w (Finset.mem_insert_of_mem hw)),
      Finset.prod_insert hq, kpLocalHeightCharacter, mul_comm]

/-- If `S` contains all archimedean places and all finite places away from the
tame levels, the height of the complementary restriction of a family is the
product of its heights at the individual places outside `S`. -/
def KPFinitePlaceHeightProductStatement : Prop :=
  ∀ (S : Finset V), (∀ q ∉ S, q ∈ kpNumberFieldTamePlaces n) →
    (∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S) →
    ∀ (ν : Fin r → ℂ) (x : D.RestrictedLocalCovers),
      borelIwasawaHeightCharacter ν (p (D.coverMap (D.restrictIn (S : Set V)ᶜ x))) =
        ∏ᶠ q : {q // q ∉ S}, kpLocalHeightCharacter D ν q.1 (x q.1)

theorem kpFinitePlaceHeightProduct : KPFinitePlaceHeightProductStatement D := by
  intro S hSt hSinf ν x
  let T := S ∪ (Filter.eventually_cofinite.mp x.eventually).toFinset
  have hSA : S ⊆ T := Finset.subset_union_left
  have hT (q : V) (hq : q ∉ T) : x q ∈ D.liftedLevel q := by
    by_contra hn
    exact hq (Finset.mem_union_right S ((Set.Finite.mem_toFinset _).mpr hn))
  have hres : (T : Set V) ∩ (S : Set V)ᶜ = (↑(T \ S) : Set V) := by
    ext q
    simp
  have hcompl : (T : Set V)ᶜ ∩ (S : Set V)ᶜ = (T : Set V)ᶜ :=
    Set.inter_eq_left.mpr fun _ h h' => h (hSA h')
  rw [borelIwasawaHeightCharacter_projection_coverMap_eq_mul D
      (S := (T : Set V)) (fun w => hSA (hSinf w)) ν,
    restrictIn_restrictIn_inter, restrictIn_restrictIn_inter, hres, hcompl,
    borelIwasawaHeightCharacter_coverMap_restrictIn_compl_eq_one D
      (fun q hq => hSt q (fun h => hq (hSA h))) (fun w => hSA (hSinf w)) ν x hT, mul_one,
    height_restrictIn_eq_prod D ν x (T \ S) (fun w h => (Finset.mem_sdiff.mp h).2 (hSinf w))]
  symm
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := (T \ S).subtype fun q => q ∉ S)]
  · exact Finset.prod_subtype_of_mem (fun q => kpLocalHeightCharacter D ν q (x q))
      (fun q hq => (Finset.mem_sdiff.mp hq).2)
  · intro q hq
    have hqT : q.1 ∈ T := by
      by_contra hn
      exact hq (kpLocalHeightCharacter_eq_one_of_mem_level D hSt hSinf ν q.1 q.2 (hT q.1 hn))
    simp [hqT, q.2]

end Langlands.KazhdanPatterson
