import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionProof
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine

/-! # Finite product coordinates and anti-genuine tensors for arbitrary KP rank -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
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

open NormalizedTwoCocycle.Extension (sectionMap)
open private map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
    (C : KPTraceCoverData hζ (r+1) c) (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "I" => KTheory.NumberFieldPlace K
local notation "L" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "A" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)

omit [NeZero n] in
private theorem isOpen_selectedOutside (hv : ∀ w : {v : FinitePlace K // v ∉ V},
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
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => (∀ v : V, ((σ) v).Extension)
local notation "e" => fun v : V => C.traceLocalEquiv v.val
local notation "q" => kpJointCoordinates (D).liftedLevel V e
local notation "Y" => kpFiniteAdelicCover D

/-- Descend the selected local covers and the outside lifted levels. -/
def selectedCoverMap : U × G →* Y :=
  (C.traceFiniteMap.comp q).codRestrict Y (fun _ => C.traceFiniteMap_mem _)

theorem selectedCoverMap_val (z : U × G) : (C.selectedCoverMap V z).val = (D).coverMap (q z) := by
  apply congrArg (D).coverMap
  apply RestrictedProduct.ext
  rintro (v|v)
  · exact (D).restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces])
  · exact (D).restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v))

theorem selectedCoverMap_single (v : V) (x : ((σ) v).Extension) :
    (C.selectedCoverMap V (1,Pi.mulSingle v x)).val =
      kpFinitePlaceTwistedAdelicEmbedding hζ v.val c C.hc C.ρ C.hJ C.s C.hs x := by
  change C.traceFiniteMap (q _) = _
  rw [kpJointCoordinates.single]
  exact C.traceFiniteMap_inclusion v.val x

/-- Any coefficient discrepancy of a section lift can be supplied at one selected place. -/
theorem selectedCoverMap_range (hV : V.Nonempty) (b : Y) :
    b ∈ (C.selectedCoverMap V).range ↔ ∀ w : W, b.val.right (.inl w.val) ∈ L (.inl w.val) := by
  constructor
  · rintro ⟨z,rfl⟩ w
    rw [selectedCoverMap_val, RestrictedProductCocycleData.coverMap_right_apply,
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
    rw [map_mul,Subgroup.coe_mul,selectedCoverMap_val,selectedCoverMap_val,he]
    unfold a
    rw [kpJointCoordinates.single,MulEquiv.apply_symm_apply]
    change (D).localEmbedding (.inl v) y * _ = _
    rw [show (D).localEmbedding (.inl v) y = _ from (D).localEmbedding_inl _ _]
    exact finiteFamily_lift D b

private local instance (i : I) : TopologicalSpace ((D).localCocycle i).Extension := C.topology i
private local instance (i : I) : IsTopologicalGroup ((D).localCocycle i).Extension := C.group i
private local instance : TopologicalSpace (D).cocycle.Extension := (D).adelicTopology
private local instance : IsTopologicalGroup (D).cocycle.Extension := (D).adelic_isTopologicalGroup C.levels

theorem compact_selectedCoverTail (hv : ∀ w : {v : FinitePlace K // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    CompactSpace U := by
  let : ∀ w : W, CompactSpace ((D).liftedLevel (.inl w.val)) := fun w =>
    isCompact_iff_compactSpace.mp (isCompact_kpLiftedLevel D w.val (hv w) (C.proj _)
      (C.isOpen_traceLevel w.val (hv w)))
  infer_instance

theorem isOpen_selectedCoverMap (hv : ∀ w : {v : FinitePlace K // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hV : V.Nonempty) : IsOpen ((C.selectedCoverMap V).range : Set Y) := by
  have hp := ((D).adelicProjection_isLocalHomeomorph C.levels C.proj).continuous
  convert (isOpen_selectedOutside V hv).preimage (hp.comp (continuous_subtype_val (p := fun b => b ∈ Y))) using 1
  exact Set.ext fun b => C.selectedCoverMap_range V hV b



theorem proper_selectedCoverMap (hv : ∀ w : {v : FinitePlace K // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ))) :
    letI : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
    IsProperMap (C.selectedCoverMap V) := by
  let : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
  let := C.topology
  let := C.compact_selectedCoverTail V hv
  have := TraceFormula.finiteAdelicGL_t2Space K (r+1)
  have := (finiteProjection_cover D C.levels C.proj).t2Space
  have := (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
  let E (v : V) := (C.traceLocalHomeomorph v.val (S v)).symm.toHomeomorph
  have hq : Continuous (C.selectedCoverMap V) := by
    have h : Continuous fun z => (C.selectedCoverMap V z).val := by
      simp_rw [selectedCoverMap_val]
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
  rw [selectedCoverMap_val,RestrictedProductCocycleData.coverMap_right_apply,
    kpJointCoordinates.inside _ _ _ _ v]
  rfl

/-- Proper coordinates with open image in the finite cover. -/
def selectedCoverProduct (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
    (hV : V.Nonempty) (ht : ∀ w : W,
    (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
    kpJointOpenProduct U G Y :=
  letI : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
  ⟨C.selectedCoverMap V, C.proper_selectedCoverMap V ht S, C.isOpen_selectedCoverMap V ht hV⟩

section Tensor
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property

/-- The tensor factors in restricted product coordinates. At unselected finite
places use the unit for the lifted level and the inverse coefficient character. -/
def selectedCoverFactors (u : ∀ v : V, ((σ) v).Extension → ℂ) (i : FinitePlace K) :
    ((D).localCocycle (.inl i)).Extension → ℂ :=
  if hi : i ∈ V then u ⟨i,hi⟩ ∘ (C.traceLocalEquiv i).symm else kpTraceTailUnit D C.ε.val (.inl i)

theorem selectedCoverCovariance (u : ∀ v, ((σ) v).Extension → ℂ)
    (hu : ∀ v a x, u v (inl ((σ) v) a * x) = (((ε) v).val a : ℂ)⁻¹ * u v x) :
    let t := selectedCoverFactors C V u
    ∀ v a x, t v (inl ((D).localCocycle (.inl v)) a * x) = (C.ε.val⁻¹ a : ℂ) * t v x := by
  intro t v a x
  by_cases h : v ∈ V
  · let jv := WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
    have he : jv (inl ((D).localCocycle (.inl v)) a) =
        inl (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ) (kpFinitePlaceCoefficientEquiv hζ v a) :=
      map_inl C v a
    have hh : ((ε) ⟨v,h⟩).val (kpFinitePlaceCoefficientEquiv hζ v a) = C.ε.val a := by
      simp only [kpFinitePlaceCoefficientCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
    dsimp only [t, selectedCoverFactors]
    rw [dite_eq_left h, Function.comp_apply, map_mul]
    change u ⟨v,h⟩ (jv (inl _ a) * jv x) = _
    rw [he, hu, hh, MonoidHom.inv_apply, Function.comp_apply]
    simp
    rfl
  · dsimp only [t, selectedCoverFactors]
    rw [dite_eq_right h]
    exact kpTraceTailUnit_genuine _ _ _ _ _

local notation "p" => kpJointCoordinates (D).liftedLevel V e
local notation "F" => finiteCoverExtension D C.ε.val
variable (t : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension → ℂ)
local notation "T" => selectedCoverFactors C V t

theorem selectedCoverGenuine (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n)
    (ht : ∀ (i : FinitePlace K) (b : rootsOfUnity n K) (x : ((D).localCocycle (.inl i)).Extension),
      T i (inl ((D).localCocycle (.inl i)) b * x) = (C.ε.val⁻¹ b : ℂ) * T i x) :
    (D).IsGenuineLocalFactors C.ε.val⁻¹ (F T) := by
  constructor
  · rintro (i|i)
    · exact ht i
    · exact kpTraceTailUnit_genuine D C.ε.val _
  · have h₁ : ∀ᶠ w : I in cofinite, w ∉ Set.range (Sum.inr : NumberField.InfinitePlace K → I) :=
      (Set.finite_range _).compl_mem_cofinite
    filter_upwards [h₁,(V.finite_toSet.image (Sum.inl : FinitePlace K → I)).compl_mem_cofinite] with w h hn
    rcases w with i|i
    · have hi : i ∉ V := fun hi => hn ⟨i,hi,rfl⟩
      change ∀ x ∈ (D).liftedLevel (.inl i), T i x = 1
      rw [selectedCoverFactors,dite_eq_right hi]
      exact kpTraceTailUnit_on_level D C.ε.val _ (hv ⟨i,hi⟩)
    · exact (h ⟨i,rfl⟩).elim

theorem selectedCoverPullback (hV : V.Nonempty)
    (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n)
    (ht : ∀ (i : FinitePlace K) (b : rootsOfUnity n K) (x : ((D).localCocycle (.inl i)).Extension),
      T i (inl ((D).localCocycle (.inl i)) b * x) = (C.ε.val⁻¹ b : ℂ) * T i x) :
    kpJointTensorPullback (C.selectedCoverMap V) (finiteCoverTensor D C.ε.val⁻¹ T) t := by
  have hf := selectedCoverGenuine C V t hv ht
  constructor
  · intro b hb
    apply (C.selectedCoverMap_range V hV b).mpr
    let x (i : I) := sectionMap ((D).localCocycle i) (b.val.right i)
    have hx : ∀ᶠ i in cofinite, F T i (x i) = 1 := by
      filter_upwards [hf.eventually_eq_one,b.val.right.eventually] with i hi h
      exact hi _ (((D).mem_liftedLevel_iff i _).mpr ⟨rfl,h⟩)
    have hm : Function.HasFiniteMulSupport (fun i : FinitePlace K => T i (x (.inl i))) :=
      eventually_cofinite.mp (Sum.inl_injective.tendsto_cofinite.eventually hx)
    intro w
    by_contra hn
    apply hb
    refine mul_eq_zero_of_right _ (finprod_eq_zero _ w.val ?_ hm)
    rw [selectedCoverFactors,dite_eq_right w.property,kpTraceTailUnit]
    rw [adelicTameLinearLevel,ite_eq_left (hv w)] at hn
    exact ite_eq_right hn
  · intro u g
    have he : (D).restrictedTensor (F T) (C.selectedCoverMap V (u,g)).val =
        finiteCoverTensor D C.ε.val⁻¹ T (C.selectedCoverMap V (u,g)) := finiteCoverExtension_eval D hf _
    rw [← he,C.selectedCoverMap_val,hf.restrictedTensor_coverMap,
      finprod_eq_prod_of_mulSupport_subset _ (s := V.map Function.Embedding.inl),Finset.prod_map,
      ← Finset.prod_attach V, show V.attach = (Finset.univ : Finset V) by ext; simp]
    · apply Finset.prod_congr rfl
      intro v _
      change T v.val (p (u,g) (.inl v.val)) = _
      rw [kpJointCoordinates.inside _ _ _ _ v,selectedCoverFactors,dite_eq_left v.property]
      exact congrArg (t v) ((C.traceLocalEquiv v.val).symm_apply_apply (g v))
    · rintro (i|i) hi
      · by_contra hn
        have h : i ∉ V := fun h => hn (Finset.mem_map.mpr ⟨i,h,rfl⟩)
        apply hi
        change T i (p (u,g) (.inl i)) = 1
        rw [selectedCoverFactors,dite_eq_right h,kpJointCoordinates.outside _ _ _ _ ⟨i,h⟩]
        exact kpTraceTailUnit_on_level D C.ε.val _ (hv ⟨i,h⟩) _ (u ⟨i,h⟩).property
      · exfalso
        apply hi
        change kpTraceTailUnit D C.ε.val (.inr i) 1 = 1
        unfold kpTraceTailUnit
        change (if (1 : GeneralLinear (r+1) (placeCompletion K (.inr i))) ∈ GeneralLinearGroup.integralSubgroup
          (Fin (r+1)) (kpNumberFieldIntegralRings (.inr i)) then (((C.ε.val 1)⁻¹ : ℂˣ) : ℂ) else 0) = 1
        rw [ite_eq_left (Subgroup.one_mem _),map_one,inv_one,Units.val_one]

end Tensor
end KPTraceCoverData
end Langlands.KazhdanPatterson
