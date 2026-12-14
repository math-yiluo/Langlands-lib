import Langlands.Covering.KazhdanPatterson.KPTraceCentreCoordinates
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Local restrictions of a character of the global centre -/

noncomputable section

namespace Langlands.KazhdanPatterson.kpTraceCentreCoordinates

open Filter Function
open scoped RestrictedProduct _root_.Topology Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H]
  (q : (Πʳ i, [G i, K i]) →* H)
  (hc : ∀ x, q x ∈ Subgroup.center H ↔ ∀ i, x i ∈ Subgroup.center (G i))

local notation "Z" => fun i => Subgroup.center (G i)

/-- The central homomorphism at a single coordinate. -/
def single (i : ι) : Z i →* Subgroup.center H :=
  (q.comp ((RestrictedProduct.mulSingleMonoidHom K i).comp (Z i).subtype)).codRestrict _
    fun z => (hc _).mpr fun j => by
      change RestrictedProduct.mulSingle K i z.val j ∈ Z j
      by_cases h : j = i
      · subst j
        rw [RestrictedProduct.mulSingle_eq_same]
        exact z.property
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
        exact (Z j).one_mem

variable [∀ i, TopologicalSpace (G i)] [TopologicalSpace H]
  (hq : Continuous q) (ω : Subgroup.center H →* ℂˣ) (hω : Continuous ω)

include hq in
theorem continuous_single (i : ι) : Continuous (single q hc i) := by
  let t (z : Z i) (j : (↑({i} : Finset ι) : Set ι)) : Z j := Pi.mulSingle (M := fun k => ↥(Z k)) i z j
  have ht : Continuous t := by
    apply continuous_pi
    intro j
    have hj : j.val = i := Finset.mem_singleton.mp j.property
    obtain ⟨j,hj'⟩ := j
    change j = i at hj
    subst j
    simp only [t, Pi.mulSingle_eq_same]
    exact continuous_id
  have he : (single q hc i : Z i → Subgroup.center H) = translation q hc {i} ∘ t := by
    funext z
    apply Subtype.ext
    change q (RestrictedProduct.mulSingle K i z.val) = q (insert K {i} (t z))
    apply congrArg q
    apply RestrictedProduct.ext
    intro j
    change RestrictedProduct.mulSingle K i z.val j =
      if h : j ∈ ({i} : Finset ι) then (Pi.mulSingle (M := fun k => ↥(Z k)) i z j).val else (1 : G j)
    by_cases hj : j = i
    · subst j
      simp
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj, dite_eq_right (by simpa using hj)]
  rw [he]
  exact (continuous_translation q hc hq _).comp ht

include hq hω in
/-- The character kills the product of the central levels away from a fixed finite set. -/
theorem trivial_tail :
    ∃ T : Finset ι, ∀ (y : ∀ i, Z i) (hy : ∀ i, (y i).val ∈ K i), (∀ i ∈ T, y i = 1) →
      ω (lift q hc y (Eventually.of_forall hy)) = 1 := by
  let L := fun i => (K i).comap (Z i).subtype
  let f (z : ∀ i, L i) := lift q hc (fun i => (z i).val) (Eventually.of_forall fun i => (z i).property)
  have hf : Continuous f := by
    let g (z : ∀ i, L i) (i : ι) : K i := ⟨(z i).val.val, (z i).property⟩
    have hg : Continuous g := continuous_pi fun i =>
      (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply i))).subtype_mk _
    have hs : Continuous (RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) cofinite) :=
      RestrictedProduct.isEmbedding_structureMap.continuous
    exact (hq.comp (hs.comp hg)).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (map_one q)
  have hv : ∀ᶠ z in 𝓝 (1 : ∀ i, L i), ‖(ω (f z) : ℂ) - 1‖ < 1 / 2 := by
    apply (isOpen_lt (continuous_norm.comp
      ((Units.continuous_val.comp (hω.comp hf)).sub continuous_const)) continuous_const).mem_nhds
    simp [h1]
  rw [Filter.Eventually, nhds_pi, Filter.mem_pi] at hv
  obtain ⟨I,hI,t,ht,hIt⟩ := hv
  refine ⟨hI.toFinset, fun y hy h => ?_⟩
  apply Units.ext
  apply complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro n
  let z : ∀ i, L i := fun i => ⟨y i,hy i⟩
  have hz : z ^ n ∈ I.pi t := by
    intro i hi
    have hzi : z i = 1 := Subtype.ext (h i (hI.mem_toFinset.mpr hi))
    rw [Pi.pow_apply, hzi, one_pow]
    exact mem_of_mem_nhds (ht i)
  have he : f (z ^ n) = (f z) ^ n := by
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    unfold f lift
    erw [← map_pow q]
    apply congrArg q
    apply RestrictedProduct.ext
    intro i
    rfl
  have hm : ‖(ω (f (z ^ n)) : ℂ) - 1‖ < 1 / 2 := hIt hz
  rw [he, map_pow, Units.val_pow_eq_pow_val] at hm
  exact hm

include hq hω in
theorem single_tail :
    ∀ᶠ i in cofinite, ∀ z : Z i, z.val ∈ K i → ω (single q hc i z) = 1 := by
  obtain ⟨T,hT⟩ := trivial_tail q hc hq ω hω
  filter_upwards [T.finite_toSet.compl_mem_cofinite] with i hi
  intro z hz
  let y : ∀ i, Z i := Pi.mulSingle i z
  have hy : ∀ j, (y j).val ∈ K j := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [y, Pi.mulSingle_eq_same] using hz
    · simp only [y, Pi.mulSingle_eq_of_ne hj]
      exact (K j).one_mem
  have he : single q hc i z = lift q hc y (Eventually.of_forall hy) := by
    apply Subtype.ext
    change q (RestrictedProduct.mulSingle K i z.val) = q ⟨fun j => (y j).val, Eventually.of_forall hy⟩
    apply congrArg q
    apply RestrictedProduct.ext
    intro j
    change RestrictedProduct.mulSingle K i z.val j = (y j).val
    by_cases hj : j = i
    · subst j
      simp [y]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
      simp [y, hj]
  rw [he]
  exact hT y hy fun j hj => Pi.mulSingle_eq_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _

include hq hω in
/-- The value at any lift is the finite product of the values of the local restrictions. -/
theorem character_product (y : ∀ i, Z i) (hy : ∀ᶠ i in cofinite, (y i).val ∈ K i) :
    HasFiniteMulSupport (fun i => (ω (single q hc i (y i)) : ℂ)) ∧
    (ω (lift q hc y hy) : ℂ) = ∏ᶠ i, (ω (single q hc i (y i)) : ℂ) := by
  have hf : HasFiniteMulSupport (fun i => (ω (single q hc i (y i)) : ℂ)) := by
    apply eventually_cofinite.mp
    filter_upwards [single_tail q hc hq ω hω, hy] with i hi hi'
    rw [hi _ hi']
    rfl
  obtain ⟨T,hT⟩ := trivial_tail q hc hq ω hω
  let S := T ∪ (eventually_cofinite.mp hy).toFinset ∪ hf.toFinset
  refine ⟨hf, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun i hi =>
    Finset.mem_union_right _ (hf.mem_toFinset.mpr hi))]
  have hs : ∀ i ∉ S, (y i).val ∈ K i ∧ (i ∈ T → y i = 1) := by
    intro i hi
    simp only [S, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred, not_or, not_not] at hi
    exact ⟨hi.1.2, fun h => (hi.1.1 h).elim⟩
  clear_value S
  clear hf
  induction S using Finset.induction_on generalizing y with
  | empty =>
    have he := hT y (fun i => (hs i (Finset.notMem_empty _)).1)
      (fun i => (hs i (Finset.notMem_empty _)).2)
    rw [Finset.prod_empty, he]
    rfl
  | @insert a S ha ih =>
    let x := fun i => if i = a then (1 : Z i) else y i
    have hx : ∀ᶠ i in cofinite, (x i).val ∈ K i := by
      filter_upwards [hy, eventually_cofinite_ne a] with i hi hi'
      simpa only [x, ite_eq_right hi'] using hi
    have hs' : ∀ i ∉ S, (x i).val ∈ K i ∧ (i ∈ T → x i = 1) := by
      intro i hi
      by_cases h : i = a
      · simp [x, h]
      · simpa only [x, ite_eq_right h] using hs i (by simp [hi,h])
    have he : lift q hc y hy = single q hc a (y a) * lift q hc x hx := by
      apply Subtype.ext
      change q ⟨fun i => (y i).val, hy⟩ =
        q (RestrictedProduct.mulSingle K a (y a).val) * q ⟨fun i => (x i).val, hx⟩
      erw [← map_mul q]
      apply congrArg q
      apply RestrictedProduct.ext
      intro i
      change (y i).val = RestrictedProduct.mulSingle K a (y a).val i * (x i).val
      by_cases h : i = a
      · subst i
        simp [x]
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, one_mul]
        simp [x,h]
    rw [he, map_mul, Units.val_mul, Finset.prod_insert ha, ih x hx hs']
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      simp only [x, ite_eq_right (show i ≠ a from fun h => ha (h ▸ hi))]

end Langlands.KazhdanPatterson.kpTraceCentreCoordinates
