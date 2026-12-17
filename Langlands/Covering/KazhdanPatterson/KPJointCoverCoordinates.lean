import Langlands.Covering.KazhdanPatterson.KPJointCoordinates
import Langlands.Covering.KazhdanPatterson.KPTraceJointLevel
import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentProof
import Langlands.Covering.KazhdanPatterson.KPArchAdelicTensors

/-! # Product coordinates for the finite adelic cover -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Global KTheory KPArchRadial Filter Langlands.Covering.CentralCover
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection inl)
open private finiteFamily finiteFamily_lift finiteFamily_inr from Langlands.Covering.KazhdanPatterson.KPArchAdelicTensors
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0) (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "I" => KTheory.NumberFieldPlace K
local notation "L" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2
local notation "A" => fun i => GeneralLinear 2 (KTheory.placeCompletion K i)

omit [NeZero n] in
theorem isOpen_kpJointOutside (hv : ∀ w : {v : FinitePlace K // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    IsOpen {x : Πʳ i, [A i, L i] | ∀ w : W, x (.inl w.val) ∈ L (.inl w.val)} := by
  let O : ∀ i : I, Set (A i)
    | .inl v => if v ∈ V then Set.univ else L (.inl v)
    | .inr _ => Set.univ
  have ho (i : I) : IsOpen (O i) := by
    cases i with
    | inr => exact isOpen_univ
    | inl v =>
      by_cases h : v ∈ V
      · simp [O,h]
      · have hv' : (Sum.inl v : I) ∈ kpNumberFieldTamePlaces (K := K) n := hv ⟨v,h⟩
        simp only [O,h,ite_false,adelicTameLinearLevel,hv',ite_true]
        exact GeneralLinearGroup.isOpen_integralSubgroup _ _ (isOpen_kpNumberFieldIntegralRings (K := K) (.inl v))
  have hs : ∀ᶠ i in cofinite, (L i : Set (A i)) ⊆ O i := by
    apply Eventually.of_forall
    rintro (v|v) <;> simp [O]
    split <;> simp
  convert RestrictedProduct.isOpen_coordinateBox O ho hs using 1
  ext x
  constructor
  · intro h
    rintro (v|v)
    · by_cases hh : v ∈ V
      · simp [O,hh]
      · simp only [O,hh,ite_false]
        exact h ⟨v,hh⟩
    · exact Set.mem_univ _
  · intro h w
    have hh := h (.inl w.val)
    simp only [O,w.property,ite_false] at hh
    exact hh

namespace KPTraceCoverData
local notation "D" => C.datum
local notation "U" => kpJointTail (D).liftedLevel V
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => (∀ v : V, ((σ) v).Extension)
local notation "e" => fun v : V => C.traceLocalEquiv v.val
local notation "q" => kpJointCoordinates (D).liftedLevel V e
local notation "Y" => kpFiniteAdelicCover D

/-- Descend the selected local covers and the outside lifted levels. -/
def jointCoverMap : U × G →* Y :=
  (C.traceFiniteMap.comp q).codRestrict Y (fun _ => C.traceFiniteMap_mem _)

theorem jointCoverMap_val (z : U × G) : (C.jointCoverMap V z).val = (D).coverMap (q z) := by
  apply congrArg (D).coverMap
  apply RestrictedProduct.ext
  rintro (v|v)
  · exact (D).restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces])
  · exact (D).restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v))

theorem jointCoverMap_single (v : V) (x : ((σ) v).Extension) :
    (C.jointCoverMap V (1,Pi.mulSingle v x)).val =
      kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs x := by
  change C.traceFiniteMap (q _) = _
  rw [kpJointCoordinates.single]
  exact C.traceFiniteMap_inclusion v.val x

theorem jointCoverMap_tail_single (w : W) (x : ((D).liftedLevel (.inl w.val))) :
    (C.jointCoverMap V (Pi.mulSingle w x,1)).val = (D).localEmbedding (.inl w.val) x.val := by
  rw [jointCoverMap_val, kpJointCoordinates.tail_single]
  rfl

/-- Any coefficient discrepancy of a section lift can be supplied at one selected place. -/
theorem jointCoverMap_range (hV : V.Nonempty) (b : Y) :
    b ∈ (C.jointCoverMap V).range ↔ ∀ w : W, b.val.right (.inl w.val) ∈ L (.inl w.val) := by
  constructor
  · rintro ⟨z,rfl⟩ w
    rw [jointCoverMap_val, RestrictedProductCocycleData.coverMap_right_apply,
      kpJointCoordinates.outside _ _ _ _ w]
    exact (((D).mem_liftedLevel_iff _ _).mp (z.1 w).property).2
  · intro h
    have ho (i : FinitePlace K) (hi : i ∉ V) :
        finiteFamily D b (.inl i) ∈ (D).liftedLevel (.inl i) :=
      ((D).mem_liftedLevel_iff _ _).mpr ⟨rfl,h ⟨i,hi⟩⟩
    obtain ⟨z,hz⟩ := kpJointCoordinates.exists_apply (D).liftedLevel V e (finiteFamily D b) ho
    have he : q z = finiteFamily D b := by
      apply RestrictedProduct.ext
      rintro (v|v)
      · exact hz v
      · exact (finiteFamily_inr D b v).symm
    obtain ⟨v,hv'⟩ := hV
    let t : V := ⟨v,hv'⟩
    let y := inl ((D).localCocycle (.inl v)) b.val.left
    let a : G := Pi.mulSingle t ((e t).symm y)
    refine ⟨(1,a)*z,Subtype.ext ?_⟩
    rw [map_mul,Subgroup.coe_mul,jointCoverMap_val,jointCoverMap_val,he]
    unfold a
    rw [kpJointCoordinates.single,MulEquiv.apply_symm_apply]
    change (D).localEmbedding (.inl v) y * _ = _
    rw [show (D).localEmbedding (.inl v) y = _ from (D).localEmbedding_inl _ _]
    exact finiteFamily_lift D b

private local instance (i : I) : TopologicalSpace ((D).localCocycle i).Extension := C.topology i
private local instance (i : I) : IsTopologicalGroup ((D).localCocycle i).Extension := C.group i
private local instance : TopologicalSpace (D).cocycle.Extension := (D).adelicTopology
private local instance : IsTopologicalGroup (D).cocycle.Extension := (D).adelic_isTopologicalGroup C.levels

theorem compact_jointCoverTail (hv : ∀ w : {v : FinitePlace K // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    CompactSpace U := by
  let : ∀ w : W, CompactSpace ((D).liftedLevel (.inl w.val)) := fun w =>
    isCompact_iff_compactSpace.mp (isCompact_kpLiftedLevel D w.val (hv w) (C.proj _)
      (C.isOpen_traceLevel w.val (hv w)))
  infer_instance

theorem isOpen_jointCoverMap (hv : ∀ w : {v : FinitePlace K // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hV : V.Nonempty) : IsOpen ((C.jointCoverMap V).range : Set Y) := by
  have hp := ((D).adelicProjection_isLocalHomeomorph C.levels C.proj).continuous
  convert (isOpen_kpJointOutside V hv).preimage (hp.comp (continuous_subtype_val (p := fun b => b ∈ Y))) using 1
  exact Set.ext fun b => C.jointCoverMap_range V hV b



theorem proper_jointCoverMap (hv : ∀ w : {v : FinitePlace K // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ))) :
    letI : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
    IsProperMap (C.jointCoverMap V) := by
  let : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
  let := C.topology
  let := C.compact_jointCoverTail V hv
  have := TraceFormula.finiteAdelicGL_t2Space K 2
  have := (finiteProjection_cover D C.levels C.proj).t2Space
  have := (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
  let E (v : V) : ((σ) v).Extension ≃ₜ ((D).localCocycle (.inl v.val)).Extension :=
    { (e v).toEquiv with
      continuous_toFun := (e v).symm.toEquiv.continuous_symm_iff.mpr (C.isHomeomorph_twisted v.val (S v)).isOpenMap
      continuous_invFun := (C.isHomeomorph_twisted v.val (S v)).continuous }
  have hq : Continuous (C.jointCoverMap V) := by
    have h : Continuous fun z => (C.jointCoverMap V z).val := by
      simp_rw [jointCoverMap_val]
      exact (D).continuous_coverMap.comp (kpJointCoordinates.continuous _ _ _ (fun v => (E v).continuous))
    exact h.subtype_mk _
  have hp (i : I) : IsProperMap (projection ((D).localCocycle i)) := by
    apply Global.isProperMap_groupHom_of_finiteKernel (C.proj i).continuous (C.proj i).isOpenMap
      (NormalizedTwoCocycle.Extension.projection_surjective _)
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    exact Set.finite_range _
  have hc := ((D).adelicProjection_isLocalHomeomorph C.levels C.proj).continuous
  refine kpJointOpenProduct.proper_of_coordinates hq
    (fun v => projection ((D).localCocycle (.inl v.val)) ∘ E v)
    (fun v => (hp _).comp (E v).isProperMap) (fun v b => b.val.right (.inl v.val))
    (fun v => (RestrictedProduct.continuous_eval _).comp (hc.comp continuous_subtype_val)) ?_
  intro z v
  rw [jointCoverMap_val,RestrictedProductCocycleData.coverMap_right_apply,
    kpJointCoordinates.inside _ _ _ _ v]
  rfl

/-- Proper coordinates with open image in the finite cover. -/
def jointCoverCoordinates (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
    (hV : V.Nonempty) (ht : ∀ w : W,
    (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
    kpJointOpenProduct U G Y :=
  letI : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
  ⟨C.jointCoverMap V, C.proper_jointCoverMap V ht S, C.isOpen_jointCoverMap V ht hV⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
