import Langlands.Covering.KazhdanPatterson.KPFixedCentreBlockMap
import Langlands.Covering.KazhdanPatterson.KPTraceCoverTensor

/-! # The finite kernel and tensor pullback in product coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

open Filter
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction

variable {I P : Type} {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type} [CommGroup A] (D : RestrictedProductCocycleData K A)
  (v : P ↪ I) (S : Set I)

local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "U" => D.liftedLevel
local notation "B" => kpBlockMap U v S

section
variable [Finite P] [Finite S]

/-- The three product blocks mapped into the adelic extension. -/
def kpBlockCover : KPBlockDomain U v S →* D.cocycle.Extension := D.coverMap.comp B

variable {v S} (hd : ∀ p, v p ∉ S)

include hd in
theorem kpBlockCover_finite_ker [Finite A] :
    ((D.kpBlockCover v S).ker : Set (KPBlockDomain U v S)).Finite := by
  let T := Set.range v ∪ S
  let : Finite T := ((Set.finite_range v).union (Set.toFinite S)).to_subtype
  let a (z : (D.kpBlockCover v S).ker) (i : T) := (B z.val i.val).left
  suffices Function.Injective a from Set.finite_coe_iff.mp (Finite.of_injective a this)
  intro x y he
  apply Subtype.ext
  apply kpBlockMap.injective U hd
  apply RestrictedProduct.ext
  intro i
  apply NormalizedTwoCocycle.Extension.ext
  · by_cases hi : i ∈ T
    · exact congrFun he ⟨i,hi⟩
    have h (z : KPBlockDomain U v S) := (D.mem_liftedLevel_iff i _).mp
      (kpBlockMap.mem_box U z ⟨i,hi⟩)
    exact (h x.val).1.trans (h y.val).1.symm
  exact (((D.mem_ker_coverMap_iff _).mp x.property).1 i).trans
    (((D.mem_ker_coverMap_iff _).mp y.property).1 i).symm

include hd in
theorem mem_kpBlockCover_range_iff (hT : (Set.range v ∪ S).Nonempty) (x : D.cocycle.Extension) :
    x ∈ (D.kpBlockCover v S).range ↔ ∀ i ∉ Set.range v ∪ S, x.right i ∈ K i := by
  constructor
  · rintro ⟨z,rfl⟩ i hi
    exact ((D.mem_liftedLevel_iff i _).mp (kpBlockMap.mem_box U z ⟨i,hi⟩)).2
  intro hx
  obtain ⟨j,hj⟩ := hT
  let y : D.RestrictedLocalCovers :=
    ⟨fun i => ⟨if i = j then x.left else 1, x.right i⟩, by
      filter_upwards [x.right.eventually, eventually_cofinite_ne j] with i hi hn
      exact (D.mem_liftedLevel_iff i _).mpr ⟨ite_eq_right hn, hi⟩⟩
  have hy : y ∈ kpBlockMap.box U (v := v) (S := S) := by
    intro i
    exact (D.mem_liftedLevel_iff i.val _).mpr
      ⟨ite_eq_right (fun h : i.val = j => i.property (h.symm ▸ hj)), hx _ i.property⟩
  have he : D.coverMap y = x := by
    refine NormalizedTwoCocycle.Extension.ext ?_ rfl
    change (∏ᶠ i, if i = j then x.left else 1) = x.left
    rw [finprod_eq_single _ j fun i hi => ite_eq_right hi, ite_eq_left rfl]
  let : ∀ i, TopologicalSpace (L i) := fun _ => ⊤
  let e := kpBlockMap.chart U hd
  refine ⟨e.symm ⟨y,hy⟩, ?_⟩
  exact (congrArg (fun z => D.coverMap z.val) (e.apply_symm_apply ⟨y,hy⟩)).trans he

variable [Nonempty I] [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

include hd in
theorem kpBlockCover_maps (ho : ∀ i ∉ Set.range v ∪ S, IsOpen (U i : Set (L i))) :
    Continuous (D.kpBlockCover v S) ∧ IsOpenMap (D.kpBlockCover v S) := by
  have h := D.coverMap_isOpenQuotientMap
    (mem_of_superset ((Set.finite_range v).union (Set.toFinite S)).compl_mem_cofinite ho)
  exact ⟨h.continuous.comp (kpBlockMap.continuous U hd),
    h.isOpenMap.comp (kpBlockMap.isOpenMap U hd ho)⟩

end

variable [Nonempty I] {v S} (hd : ∀ p, v p ∉ S)
  {χ : A →* ℂˣ} {f : ∀ i, (D.localCocycle i).Extension → ℂ} (hf : D.IsGenuineLocalFactors χ f)

include hd hf in
theorem restrictedTensor_zero_off_kpBlockCover [Finite P] [Finite S]
    (hT : (Set.range v ∪ S).Nonempty)
    (ht : ∀ i ∉ Set.range v ∪ S, ∀ g, f i g ≠ 0 → g.right ∈ K i)
    (x : D.cocycle.Extension) (hx : x ∉ (D.kpBlockCover v S).range) :
    D.restrictedTensor f x = 0 := by
  obtain ⟨y,rfl⟩ := D.coverMap_surjective x
  rw [D.mem_kpBlockCover_range_iff hd hT] at hx
  push Not at hx
  obtain ⟨i,hi,h⟩ := hx
  rw [hf.restrictedTensor_coverMap]
  exact finprod_eq_zero _ i (Classical.byContradiction fun hn => h (ht i hi _ hn)) (hf.hasFiniteMulSupport y)

include hd hf in
theorem restrictedTensor_kpBlockCover [Fintype P] [Fintype S]
    (ht : ∀ i ∉ Set.range v ∪ S, ∀ g ∈ U i, f i g = 1)
    (z : KPBlockDomain U v S) :
    D.restrictedTensor f (D.kpBlockCover v S z) =
      (∏ p, f (v p) (z.1 p)) * ∏ i : S, f i.val (z.2.1 i) := by
  let X := Finset.univ.map v
  let Y := Finset.univ.map (Function.Embedding.subtype (· ∈ S))
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp he
    exact hd p ((show j.val = v p from hj) ▸ j.property)
  change D.restrictedTensor f (D.coverMap (B z)) = _
  rw [hf.restrictedTensor_coverMap, finprod_eq_prod_of_mulSupport_subset (s := X ∪ Y),
    Finset.prod_union dis, Finset.prod_map, Finset.prod_map]
  · simp only [Function.Embedding.subtype_apply, kpBlockMap.selected, kpBlockMap.second U hd]
  intro i hi
  by_contra hn
  have h : i ∉ Set.range v ∪ S := by
    rintro (⟨p,rfl⟩|hs)
    · exact hn (Finset.mem_union.mpr (.inl (Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩)))
    · exact hn (Finset.mem_union.mpr (.inr (Finset.mem_map.mpr ⟨⟨i,hs⟩,Finset.mem_univ _,rfl⟩)))
  exact hi (ht i h _ (kpBlockMap.mem_box U z ⟨i,h⟩))

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
