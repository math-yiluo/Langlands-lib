import Langlands.Covering.KazhdanPatterson.KPJointLevelSubgroupStatement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson

open Langlands.Global NumberField IsDedekindDomain KTheory KPTraceCoverData
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.CentralCover
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Filter _root_.Topology
open scoped Filter
open scoped CategoryTheory.MonObj

private theorem open_outside {I : Type} {G : I → Type} [∀ i, TopologicalSpace (G i)]
    (U : ∀ i, Set (G i)) (p : I → Prop) (ho : ∀ i, p i → IsOpen (U i)) :
    IsOpen {x : Πʳ i, [G i, U i] | ∀ i, p i → x i ∈ U i} := by
  simp_rw +instances [RestrictedProduct.topologicalSpace_eq_iSup cofinite, isOpen_iSup_iff,
    isOpen_coinduced]
  intro S hS
  rw [le_principal_iff] at hS
  convert (isOpen_set_pi (hS.inter_of_left {i | p i})
    (s := U) (fun i h => ho i h.2)).preimage RestrictedProduct.continuous_coe
  ext x
  refine ⟨fun h i hi => h i hi.2, fun h i hi => ?_⟩
  by_cases hS' : i ∈ S
  · exact x.2 hS'
  · exact h i ⟨hS', hi⟩

private theorem mem_joint {I P : Type} [DecidableEq I] [Fintype P]
    {G : I → Type} [∀ i, Group (G i)] (U : ∀ i, Subgroup (G i))
    (v : P ↪ I) {D : P → Type} [∀ i, Group (D i)] (e : ∀ i, D i ≃* G (v i))
    (L : ∀ i, Subgroup (D i)) (x : Πʳ i, [G i, U i])
    (ho : ∀ i, i ∉ Set.range v → x i ∈ U i) (hs : ∀ i, (e i).symm (x (v i)) ∈ L i) :
    x ∈ kpJointLevel (fun i => (RestrictedProduct.mulSingleMonoidHom U (v i)).comp (e i).toMonoidHom)
      (kpOutsideLevel U (Set.range v)) L := by
  classical
  let W := kpJointLevel (fun i => (RestrictedProduct.mulSingleMonoidHom U (v i)).comp (e i).toMonoidHom)
    (kpOutsideLevel U (Set.range v)) L
  suffices ∀ s : Finset P, ∀ y : Πʳ i, [G i, U i], (∀ i, i ∉ Set.range v → y i ∈ U i) →
      (∀ i, (e i).symm (y (v i)) ∈ L i) → (∀ i, i ∉ s → y (v i) = 1) → y ∈ W by
    exact this Finset.univ x ho hs (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy _ h
    apply (show kpOutsideLevel U (Set.range v) ≤ W from le_sup_left)
    have ht : ∀ i ∈ Set.range v, y i = 1 := by rintro _ ⟨i, rfl⟩; exact h i (by simp)
    refine ⟨fun i => ?_, ht⟩
    by_cases hi : i ∈ Set.range v
    · rw [ht i hi]; exact (U i).one_mem
    · exact hy i hi
  | @insert a s ha ih =>
    intro y hy hL h
    let b := RestrictedProduct.mulSingle U (v a) (y (v a))
    have hb : b ∈ W := by
      apply (le_sup_right.trans (le_refl W) : (⨆ i, (L i).map
        ((RestrictedProduct.mulSingleMonoidHom U (v i)).comp (e i).toMonoidHom)) ≤ W)
      apply Subgroup.mem_iSup_of_mem a
      refine ⟨_, hL a, ?_⟩
      change RestrictedProduct.mulSingle U (v a) (e a ((e a).symm _)) = _
      rw [MulEquiv.apply_symm_apply]
    have hdiff (i : I) (hi : i ≠ v a) : (b⁻¹ * y) i = y i := by
      change (b i)⁻¹ * y i = _
      rw [show b i = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ hi, inv_one, one_mul]
    have he : (b⁻¹ * y) (v a) = 1 := by
      change (b (v a))⁻¹ * y (v a) = _
      rw [show b (v a) = y (v a) from RestrictedProduct.mulSingle_eq_same U (v a) _, inv_mul_cancel]
    suffices b⁻¹ * y ∈ W by simpa only [mul_inv_cancel_left] using W.mul_mem hb this
    refine ih _ (fun i hi => ?_) (fun i => ?_) (fun i hi => ?_)
    · rw [hdiff i (fun heq => hi ⟨a, heq.symm⟩)]
      exact hy i hi
    · by_cases hia : i = a
      · subst i; rw [he, map_one]; exact (L a).one_mem
      · rw [hdiff _ (v.injective.ne hia)]; exact hL i
    · by_cases hia : i = a
      · subst i; exact he
      · rw [hdiff _ (v.injective.ne hia)]; exact h i (by simp [hi, hia])

private theorem small_chart {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    [One E] [One F] {p : E → F} (hp : IsLocalHomeomorph p) (h : p 1 = 1) :
    ∀ᶠ x in 𝓝 (1 : E), p x = 1 → x = 1 := by
  obtain ⟨e, h1, he⟩ := hp 1
  filter_upwards [e.open_source.mem_nhds h1] with x hx hpx
  exact e.injOn hx h1 (by rw [← he, hpx, h])

open GeneralLinearGroupPoints

/-- The selected open subgroups and outside tame lifts generate a level
whose image contains a neighborhood in the full finite preimage. -/
theorem kpJointLevelSubgroup : KPJointLevelSubgroupStatement := by
  intro K _ _ n _ hζ C V hv U inc σ B L
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let : ∀ v, TopologicalSpace (σ v).Extension := fun v => (B v).topology
  let R := C.datum.RestrictedLocalCovers
  let D := C.datum
  let e := fun v : V => C.traceLocalEquiv v.val
  let P := fun i : KTheory.NumberFieldPlace K => i ∉ Set.range (selected V) ∧ i ∉ kpArchimedeanPlaces K
  have hfin (x : D.cocycle.Extension) :
      AdelicGroupPoints.infinite K _ (kpCoverProjection D x) = 1 ↔ x ∈ kpFiniteAdelicCover D := by
    rw [← (infiniteHomeomorph K 2).injective.eq_iff, map_one, infiniteHomeomorph_infinite]
    change AdelicGL.infinite K 2 (adelicEquiv K 2 ((adelicEquiv K 2).symm _)) = 1 ↔ _
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact (hfin _).mpr (C.traceFiniteMap_mem x)
  have ho : ∀ i, P i → IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension) := by
    rintro (v | v) hv'
    · have hw := hv ⟨v, fun h => hv'.1 ⟨⟨v, h⟩, rfl⟩⟩
      let S := C.tameSplit v hw
      let := S.topology
      have h : Continuous (C.traceLocalEquiv v).symm := (C.isHomeomorph_twisted v S).continuous
      convert (S.isClopen_range_lift.isOpen.preimage h) using 1
      ext x
      have ht := C.traceLocalEquiv_level v hw ((C.traceLocalEquiv v).symm x)
      rw [MulEquiv.apply_symm_apply] at ht
      exact ht
    · exact (hv'.2 (inr_mem_kpArchimedeanPlaces v)).elim
  have h₁ : ∀ᶠ x : R in 𝓝 1, ∀ i, P i → x i ∈ D.liftedLevel i :=
    (open_outside (fun i => (D.liftedLevel i : Set (D.localCocycle i).Extension)) P ho).mem_nhds
      (show ∀ i, P i → (1 : R) i ∈ D.liftedLevel i from fun i _ => (D.liftedLevel i).one_mem)
  have h₂ : ∀ᶠ x : R in 𝓝 1, ∀ i : V, (e i).symm (x (selected V i)) ∈ L i := by
    refine eventually_all.mpr fun i => ?_
    have h : Continuous (e i).symm := (C.isHomeomorph_twisted i.val (B i)).continuous
    exact ((L i).isOpen.preimage (h.comp (RestrictedProduct.continuous_eval (selected V i)))).mem_nhds
      (show (e i).symm ((1 : R) (selected V i)) ∈ L i by
        change (e i).symm 1 ∈ L i
        rw [map_one]
        exact (L i).one_mem)
  have h₃ : ∀ᶠ x : R in 𝓝 1, ∀ v : NumberField.InfinitePlace K,
      projection (D.localCocycle (.inr v)) (x (.inr v)) = 1 → x (.inr v) = 1 := by
    refine eventually_all.mpr fun v => ?_
    have hc := (RestrictedProduct.continuous_eval (R := fun i => (D.localCocycle i).Extension)
      (A := fun i => (D.liftedLevel i : Set (D.localCocycle i).Extension)) (𝓕 := cofinite) (.inr v)).tendsto (1 : R)
    exact hc.eventually (small_chart (C.proj (.inr v)) (map_one _))
  let Z : Set R := {x | (∀ i, P i → x i ∈ D.liftedLevel i) ∧
    (∀ i : V, (e i).symm (x (selected V i)) ∈ L i) ∧
    ∀ v : NumberField.InfinitePlace K, projection (D.localCocycle (.inr v)) (x (.inr v)) = 1 → x (.inr v) = 1}
  have hz : Z ∈ 𝓝 1 := h₁.and (h₂.and h₃)
  have him := (D.coverMap_isOpenQuotientMap C.levels).isOpenMap.image_mem_nhds hz
  rw [map_one] at him
  refine ⟨_, him, ?_⟩
  rintro _ ⟨x, ⟨hxo, hxs, hxa⟩, rfl⟩ hx
  have harch : ∀ v : NumberField.InfinitePlace K, x (.inr v) = 1 := by
    intro v
    apply hxa
    change (x (.inr v)).right = 1
    rw [← kpAdelicGLEval_projection_coverMap, kpAdelicGLEval_inr_eq_archimedeanCompletionComponent,
      ArchimedeanPlaceModel.completionComponent, MonoidHom.comp_apply]
    rw [show (AdelicGL.infinite K 2).toMonoidHom (kpNumberFieldAdelicProjection D (D.coverMap x)) = 1
      from (hfin _).mp hx, map_one]
    rfl
  refine ⟨x, mem_joint D.liftedLevel (selected V) e (fun v => (L v).toSubgroup) x ?_ hxs, ?_⟩
  · rintro (v | v) h
    · exact hxo _ ⟨h, inl_notMem_kpArchimedeanPlaces v⟩
    · rw [harch]; exact (D.liftedLevel _).one_mem
  · suffices D.restrictIn (kpArchimedeanPlaces K)ᶜ x = x by exact congrArg D.coverMap this
    apply RestrictedProduct.ext
    rintro (v | v)
    · exact D.restrictIn_apply_of_mem x (inl_notMem_kpArchimedeanPlaces v)
    · rw [D.restrictIn_apply_of_notMem (S := (kpArchimedeanPlaces K)ᶜ) (i := .inr v) x (fun h => h (inr_mem_kpArchimedeanPlaces v)), harch]

end Langlands.KazhdanPatterson
