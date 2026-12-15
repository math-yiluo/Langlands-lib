import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.GroupTheory.RestrictedProductLocalCharts

/-! # The finite adelic subgroup of a joint level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open Langlands.Global NumberField IsDedekindDomain KTheory Filter _root_.Topology
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

section
variable {I : Type} [DecidableEq I] {E : I → Type} [∀ i, Group (E i)]

/-- The selected single-coordinate factors and the outside subgroup
suffice for membership in a subgroup of a restricted product. -/
theorem kpOutsideLevel_mem_of_singles (U : ∀ i, Subgroup (E i)) (S : Set I) (hS : S.Finite)
    (P : Subgroup (Πʳ i, [E i, U i])) (hP : kpOutsideLevel U S ≤ P)
    (x : Πʳ i, [E i, U i]) (ho : ∀ i ∉ S, x i ∈ U i)
    (hi : ∀ i ∈ S, RestrictedProduct.mulSingle U i (x i) ∈ P) : x ∈ P := by
  suffices ∀ T : Finset I, ∀ y : Πʳ i, [E i, U i], (∀ i ∉ S, y i ∈ U i) →
      (∀ i ∈ S, i ∉ T → y i = 1) →
      (∀ i ∈ S, RestrictedProduct.mulSingle U i (y i) ∈ P) → y ∈ P from
    this hS.toFinset x ho (fun i h h' => (h' (hS.mem_toFinset.mpr h)).elim) hi
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun y hy h _ => hP ⟨fun i => by
      by_cases he : i ∈ S
      · rw [h i he (Finset.notMem_empty i)]; exact (U i).one_mem
      · exact hy i he, fun i he => h i he (Finset.notMem_empty i)⟩
  | @insert i T _ ih =>
    intro y hy hz hs
    by_cases h : i ∈ S
    · let u := RestrictedProduct.mulSingle U i (y i)
      have he (j : I) (hj : j ≠ i) : (u⁻¹ * y) j = y j := by
        change (u j)⁻¹ * y j = _
        rw [show u j = 1 from RestrictedProduct.mulSingle_eq_of_ne U _ hj, inv_one, one_mul]
      have he' : (u⁻¹ * y) i = 1 := by
        change (u i)⁻¹ * y i = _
        simp [u]
      have hp : u⁻¹ * y ∈ P := by
        apply ih
        · intro j hj
          rw [he j (by rintro rfl; contradiction)]
          exact hy j hj
        · intro j hj hT
          by_cases e : j = i
          · exact e.symm ▸ he'
          rw [he j e, hz j hj (by simp [e, hT])]
        · intro j hj
          by_cases e : j = i
          · subst j
            rw [he']
            rw [show RestrictedProduct.mulSingle U i (1 : E i) = 1 from map_one
              (RestrictedProduct.mulSingleMonoidHom U i)]
            exact P.one_mem
          rw [he j e]
          exact hs j hj
      simpa only [u, mul_inv_cancel_left] using P.mul_mem (hs i h) hp
    · exact ih y hy (fun j hj hT => hz j hj (by
        have hji : j ≠ i := fun e => h (e ▸ hj)
        simp [hji, hT])) hs
end

namespace KPTraceCoverData
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
local notation "U" => kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
local notation "ι" => (fun v : V => C.traceFiniteInclusion v.val)
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
local notation "j" => C.traceFiniteMap
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

local notation "L" => C.datum.liftedLevel
local notation "Y" => C.datum.RestrictedLocalCovers
local notation "W" => KTheory.NumberFieldPlace K
local notation "A" => (fun i : W => (C.datum.localCocycle i).Extension)

theorem isOpen_traceLevel (v : HeightOneSpectrum (𝓞 K))
    (hv : (Sum.inl v : W) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    IsOpen (L (.inl v) : Set (A (.inl v))) := by
  let := C.topology
  let M := C.tameSplit v hv
  let := M.topology
  have he : (L (.inl v) : Set (A (.inl v))) = (C.traceLocalEquiv v).symm ⁻¹' (M.lift.range : Set _) := by
    ext x
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe,
      ← C.traceLocalEquiv_level v hv, MulEquiv.apply_symm_apply]
  rw [he]
  exact M.isClopen_range_lift.isOpen.preimage (C.isHomeomorph_twisted v M).continuous

private theorem infinite_right (z : Y) (hz : C.datum.coverMap z ∈ kpFiniteAdelicCover C.datum)
    (w : NumberField.InfinitePlace K) : (z (.inr w)).right = 1 := by
  have h : AdelicGL.infinite K (r+1) (kpNumberFieldAdelicProjection C.datum (C.datum.coverMap z)) = 1 := hz
  rw [← kpAdelicGLEval_projection_coverMap C.datum z (.inr w)]
  apply Units.ext
  ext a b
  rw [kpAdelicGLEval_apply_val]
  have h1 := congrArg (fun g : InfiniteAdelicGL K (r+1) => (g.val a b) w) h
  simp only [AdelicGL.infinite_apply] at h1
  change ((kpNumberFieldAdelicProjection C.datum (C.datum.coverMap z)).val a b).1 w = _
  rw [h1, Units.val_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

/-- The joint level inside the adelic cover. -/
def traceJointLevel (B : ∀ v, Subgroup (G v)) : Subgroup C.datum.cocycle.Extension :=
  (kpJointLevel ι U B).map j

/-- The image of the joint level contains a relative neighborhood of one
in the finite adelic cover. -/
theorem traceJointLevel_nhds (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : W) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    ∀ B : ∀ v, OpenSubgroup (G v), ∀ᶠ x in 𝓝 (1 : C.datum.cocycle.Extension),
      x ∈ kpFiniteAdelicCover C.datum → x ∈ C.traceJointLevel V (fun v => (B v).toSubgroup) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  intro B
  have hn (w : NumberField.InfinitePlace K) :
      ∃ N : Set (A (.inr w)), IsOpen N ∧ 1 ∈ N ∧ ∀ x ∈ N, x.right = 1 → x = 1 := by
    obtain ⟨chart,h1,hchart⟩ := C.proj (.inr w) 1
    refine ⟨chart.source, chart.open_source, h1, ?_⟩
    intro x hx he
    apply chart.injOn hx h1
    rw [← hchart]
    exact he
  choose N hNo hN1 hN using hn
  let O : ∀ i : W, Set (A i)
    | .inr w => N w
    | .inl v => if h : v ∈ V then (C.traceLocalEquiv v).symm ⁻¹' (B ⟨v,h⟩ : Set _)
      else (L (.inl v) : Set _)
  have hOo : ∀ i, IsOpen (O i) := by
    rintro (v|w)
    · by_cases h : v ∈ V
      · simp only [O, dite_eq_left h]
        let := (D ⟨v,h⟩).topology
        exact (B ⟨v,h⟩).isOpen.preimage (C.isHomeomorph_twisted v (D ⟨v,h⟩)).continuous
      · simp only [O, dite_eq_right h]
        exact C.isOpen_traceLevel v (hv ⟨v,h⟩)
    · exact hNo w
  have hO1 : ∀ i, 1 ∈ O i := by
    rintro (v|w)
    · by_cases h : v ∈ V
      · simp only [O, dite_eq_left h, Set.mem_preimage, map_one]
        exact (B ⟨v,h⟩).one_mem
      · simp only [O, dite_eq_right h]
        exact (L _).one_mem
    · exact hN1 w
  have hOL : ∀ᶠ i in cofinite, (L i : Set (A i)) ⊆ O i := by
    filter_upwards [(Set.finite_range (selected V)).compl_mem_cofinite,
      (Set.finite_range (Sum.inr : NumberField.InfinitePlace K → W)).compl_mem_cofinite]
    rintro (v|w) h h'
    · have hn' : v ∉ V := fun he => h ⟨⟨v,he⟩,rfl⟩
      simp only [O, dite_eq_right hn', Set.Subset.rfl]
    · exact (h' ⟨w,rfl⟩).elim
  let Z : Set Y := RestrictedProduct.coordinateBox O
  have hZ : IsOpen Z := RestrictedProduct.isOpen_coordinateBox O hOo hOL
  have hZ' := (C.datum.coverMap_isOpenQuotientMap C.levels).isOpenMap _ hZ
  have h1 : (1 : C.datum.cocycle.Extension) ∈ C.datum.coverMap '' Z :=
    ⟨1, fun i => hO1 i, map_one _⟩
  filter_upwards [hZ'.mem_nhds h1]
  rintro _ ⟨z,hz,rfl⟩ hinf
  have hzinf (w : NumberField.InfinitePlace K) : z (.inr w) = 1 :=
    hN w _ (hz (.inr w)) (C.infinite_right z hinf w)
  refine ⟨z, ?_, ?_⟩
  · apply kpOutsideLevel_mem_of_singles L _ (Set.finite_range (selected V)) _ le_sup_left z
    · rintro (v|w) h
      · have hn' : v ∉ V := fun he => h ⟨⟨v,he⟩,rfl⟩
        simpa only [O, dite_eq_right hn'] using! (show z (.inl v) ∈ O (.inl v) from hz (.inl v))
      · rw [hzinf]
        exact (L _).one_mem
    · rintro _ ⟨v,rfl⟩
      refine (show (⨆ v, (B v).toSubgroup.map (ι v)) ≤ kpJointLevel ι U
        (fun v => (B v).toSubgroup) from le_sup_right) ?_
      refine (le_iSup (fun v => (B v).toSubgroup.map (ι v)) v) ?_
      refine ⟨(C.traceLocalEquiv v.val).symm (z (.inl v.val)), ?_, ?_⟩
      · simpa only [O, dite_eq_left v.property, Set.mem_preimage] using!
          (show z (.inl v.val) ∈ O (.inl v.val) from hz (.inl v.val))
      · change RestrictedProduct.mulSingle L (.inl v.val)
          (C.traceLocalEquiv v.val ((C.traceLocalEquiv v.val).symm _)) = _
        rw [MulEquiv.apply_symm_apply]
        rfl
  · apply congrArg C.datum.coverMap
    apply RestrictedProduct.ext
    rintro (v|w)
    · exact C.datum.restrictIn_apply_of_mem z (by simp [kpArchimedeanPlaces])
    · rw [C.datum.restrictIn_apply_of_notMem z
        (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces w)), hzinf]

end KPTraceCoverData
end Langlands.KazhdanPatterson
