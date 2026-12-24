import Langlands.Covering.KazhdanPatterson.KPTracePrescribedMeasures
import Langlands.Covering.KazhdanPatterson.KPTraceLocalScalars

/-! # Proper powers on the adelic linear centre -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology Set
open scoped RestrictedProduct Classical

section Restricted
variable {ι : Type} {R : ι → Type} [∀ i, TopologicalSpace (R i)]
    {U : ∀ i, Set (R i)}

/-- A compact set in the restricted product satisfies the level conditions
uniformly outside a finite set, assuming only eventual openness. -/
theorem kpTrace_uniform_level (ho : ∀ᶠ i in cofinite, IsOpen (U i))
    {C : Set (Πʳ i, [R i, U i])} (hc : IsCompact C) :
    ∀ᶠ i in cofinite, ∀ x ∈ C, x i ∈ U i := by
  let V := fun s : Finset ι => {x : Πʳ i, [R i, U i] | ∀ i, i ∉ s → IsOpen (U i) → x i ∈ U i}
  have hv (s : Finset ι) : IsOpen (V s) := by
    simp_rw +instances [RestrictedProduct.topologicalSpace_eq_iSup cofinite, isOpen_iSup_iff,
      isOpen_coinduced]
    intro S hS
    have hf : Sᶜ.Finite := le_principal_iff.mp hS
    convert (isOpen_set_pi (hf.inter_of_left {i | i ∉ s ∧ IsOpen (U i)})
      (fun i hi => hi.2.2)).preimage (RestrictedProduct.continuous_coe (A := U) (𝓕 := 𝓟 S))
    ext x
    refine ⟨fun h i hi => h i hi.2.1 hi.2.2,fun h i hi hi' => ?_⟩
    by_cases his : i ∈ S
    · exact x.2 his
    · exact h i ⟨his,hi,hi'⟩
  have hcover : C ⊆ ⋃ s, V s := by
    intro x _
    have hx := eventually_cofinite.mp x.eventually
    exact mem_iUnion.mpr ⟨hx.toFinset,fun i hi _ => Classical.byContradiction fun hn => hi (hx.mem_toFinset.mpr hn)⟩
  obtain ⟨s,hs⟩ := hc.elim_directed_cover V hv hcover (by
    intro a b
    exact ⟨a ∪ b,fun _ hx i hi => hx i (fun h => hi (Finset.mem_union_left b h)),
      fun _ hx i hi => hx i (fun h => hi (Finset.mem_union_right a h))⟩)
  filter_upwards [ho,s.finite_toSet.compl_mem_cofinite] with i hi his
  exact fun x hx => hs hx i his hi
end Restricted

private theorem closed_centre_set {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] : IsClosed (Subgroup.center G : Set G) := by
  rw [Subgroup.coe_center,← Set.centralizer_univ]
  exact Set.isClosed_centralizer _

section Linear
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
   [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
   {U : ∀ i, Subgroup (G i)} {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
   [T2Space H] [LocallyCompactSpace H]
local notation "Z" => fun i => Subgroup.center (G i)
local notation "X" => Πʳ i, [G i, U i]

private theorem proper_on_centre (e : X ≃ₜ* H) (q : ℕ)
    (hp : ∀ i, IsProperMap (fun z : Z i => z ^ q))
    (ho : ∀ᶠ i in cofinite, IsOpen (U i : Set (G i)))
    (hu : ∀ᶠ i in cofinite, ∀ z : Z i, z.val ^ q ∈ U i ↔ z.val ∈ U i) :
    IsProperMap (fun z : Subgroup.center H => z ^ q) := by
  have : LocallyCompactSpace (Subgroup.center H) := closed_centre_set.locallyCompactSpace
  let j : Subgroup.center H → X := fun z => e.symm z.val
  have hj : IsProperMap j := e.symm.toHomeomorph.isProperMap.comp
    closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_pow q,fun C hC => ?_⟩
  let T := j '' C
  have ht : IsCompact T := hC.image hj.continuous
  let W (i : ι) := (fun z : Z i => z.val ^ q) ⁻¹' ((fun x : X => x i) '' T)
  have hw (i : ι) : IsCompact (W i) := by
    have h := closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap.comp (hp i)
    exact h.isCompact_preimage (ht.image (RestrictedProduct.continuous_eval i))
  let B (i : ι) := Subtype.val '' W i
  have hB (i : ι) : IsCompact (B i) := (hw i).image continuous_subtype_val
  have hU : ∀ᶠ i in cofinite, B i ⊆ U i := by
    filter_upwards [hu,kpTrace_uniform_level ho ht] with i hi hi'
    rintro _ ⟨z,⟨x,hx,hzx⟩,rfl⟩
    change x i = z.val ^ q at hzx
    exact (hi z).mp (by rw [← hzx]; exact hi' x hx)
  apply (hj.isCompact_preimage (kpTraceRestrictedTest.compact_box B hB hU)).of_isClosed_subset
    (hC.isClosed.preimage (continuous_pow q))
  intro z hz i
  have hzi : j z i ∈ Z i := (kpTraceCentreCoordinates.linear_centre e (j z)).mp
    (by rw [show e (j z) = z.val from e.apply_symm_apply z.val]; exact z.property) i
  refine ⟨⟨_,hzi⟩,⟨j (z^q),⟨z^q,hz,rfl⟩,?_⟩,rfl⟩
  change e.symm (z.val ^ q) i = (e.symm z.val i) ^ q
  rw [map_pow]
  rfl
end Linear

open NumberField KTheory Global GeneralLinear KPArchRadial KPArchRadial.ComplexPlace
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K

private theorem units_power_proper (v : V) (q : ℕ) (hq : 0 < q) :
    IsProperMap (fun z : (placeCompletion K v)ˣ => z ^ q) := by
  cases v with
  | inl v =>
    let F := (HeightOneSpectrum.adicAbv K v).Completion
    let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact kpTrace_isProperMap_pow (F := F) hq
  | inr v =>
    obtain ⟨_,_⟩ := completion_units_topology v
    have : T2Space (placeCompletion K (.inr v)) := inferInstanceAs (T2Space v.Completion)
    exact proper_units_pow_of_surjective hq (completion_pow_surjective v q hq)

theorem kpTrace_local_centre_pow_proper (v : V) (r q : ℕ) (hq : 0 < q) :
    IsProperMap (fun z : Subgroup.center (GeneralLinear (r+1) (placeCompletion K v)) => z ^ q) := by
  let e := scalarCenterContinuousEquiv (R := placeCompletion K v) (Nat.succ_pos r)
  convert e.toHomeomorph.isProperMap.comp ((units_power_proper v q hq).comp
    e.symm.toHomeomorph.isProperMap) using 1
  funext z
  change z ^ q = e ((e.symm z) ^ q)
  rw [map_pow,e.apply_symm_apply]

/-- Positive powering on the centre of the adelic general linear group is proper. -/
def KPTraceCentrePowerProperStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (r q : ℕ) [T2Space (AdelicGL K (r+1))] [LocallyCompactSpace (AdelicGL K (r+1))], 0 < q →
      IsProperMap (fun z : Subgroup.center (AdelicGL K (r+1)) => z ^ q)

theorem kpTraceCentrePowerProper : KPTraceCentrePowerProperStatement := by
  intro K _ _ _ r q _ _ hq
  have : ∀ v : KTheory.NumberFieldPlace K, T2Space (GeneralLinear (r+1) (placeCompletion K v)) :=
    fun v => (kpTrace_place_topology K (r+1) v).1
  apply proper_on_centre (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 (r+1)) q
    (fun v => kpTrace_local_centre_pow_proper v r q hq)
    ((kpTrace_compact_open_levels (K := K) 1 (r+1)).mono fun _ h => h.2)
  have hi : ∀ᶠ v : KTheory.NumberFieldPlace K in cofinite, v ∉ Set.range Sum.inr :=
    (Set.finite_range _).compl_mem_cofinite
  filter_upwards [hi,eventually_adelicTameLinearLevel_eq (K := K) 1 (r+1)] with v hv h
  rw [h]
  cases v with
  | inl v => exact KPTraceCoverData.central_pow_integral v q hq.ne'
  | inr v => exact (hv ⟨v,rfl⟩).elim

end Langlands.KazhdanPatterson
