import Langlands.Covering.KazhdanPatterson.KPArchFiniteSupport
import Langlands.Covering.KazhdanPatterson.KPTraceSmoothTensor
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusLocalTopology
import Langlands.Global.HeckeDeterminantLocalConstancy
import Langlands.Representation.Archimedean.FiniteCoverTopology

/-! # Common right levels for families of finite tensors -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
open scoped Classical RestrictedProduct
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Filter Set Hecke _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

variable {X : Type*}
section
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- One compact open subgroup fixes every test on the right. -/
def HasCommonRightLevel (f : X → G → ℂ) : Prop :=
  ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ ∀ x, ∀ k : U, ∀ g, f x (g * k) = f x g

variable [IsTopologicalGroup G] {f : X → G → ℂ}

theorem HasCommonRightLevel.locallyConstant (h : HasCommonRightLevel f) (x : X) :
    IsLocallyConstant (f x) := by
  obtain ⟨U,_,hu⟩ := h
  refine (IsLocallyConstant.iff_exists_open _).mpr fun g =>
    ⟨(fun z => g⁻¹ * z) ⁻¹' (U : Set G), U.isOpen.preimage (continuous_const.mul continuous_id),
      by simp, fun z hz => ?_⟩
  simpa using hu x ⟨g⁻¹*z,hz⟩ g

theorem HasCommonRightLevel.of_eventually [LocallyCompactSpace G]
    (hb : ∀ N ∈ 𝓝 (1 : G), ∃ U : OpenSubgroup G, (U : Set G) ⊆ N)
    (h : ∀ᶠ k in 𝓝 (1 : G), ∀ x g, f x (g*k) = f x g) : HasCommonRightLevel f := by
  obtain ⟨C,hc,hn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨U,hu⟩ := hb _ (inter_mem hn h)
  exact ⟨U,hc.of_isClosed_subset U.isClosed (fun _ hk => (hu hk).1),
    fun x k g => (hu k.property).2 x g⟩

/-- Equip each member with the Hecke algebra type for a prescribed measure. -/
def HasCommonRightLevel.hecke [MeasurableSpace G] (h : HasCommonRightLevel f)
    (hk : ∀ x, HasCompactSupport (f x)) (ν : _root_.MeasureTheory.Measure G) (x : X) :
    HeckeAlgebra ν := ⟨f x, h.locallyConstant x, hk x⟩

end
section
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- Common right stabilizers locally, containing the prescribed subgroups at
almost all places uniformly in the index of the test. -/
def HasLocalRightLevels (J : ∀ i, Subgroup (G i)) (f : X → ∀ i, G i → ℂ) : Prop :=
  (∀ i, ∀ᶠ k in 𝓝 (1 : G i), ∀ x g, f x i (g*k) = f x i g) ∧
    ∀ᶠ i in cofinite, ∀ k ∈ J i, ∀ x g, f x i (g*k) = f x i g

variable {J : ∀ i, Subgroup (G i)} {f : X → ∀ i, G i → ℂ}

theorem HasLocalRightLevels.of_single [∀ i, IsTopologicalGroup (G i)] (v : ι) (x₀ : X)
    (hf : ∀ i, i ≠ v → ∀ x, f x i = f x₀ i)
    (hl : ∀ i, IsLocallyConstant (f x₀ i)) (hk : ∀ i, HasCompactSupport (f x₀ i))
    (ht : ∀ᶠ i in cofinite, ∀ k ∈ J i, ∀ g, f x₀ i (g*k) = f x₀ i g)
    (hv : ∀ᶠ k in 𝓝 (1 : G v), ∀ x g, f x v (g*k) = f x v g) : HasLocalRightLevels J f := by
  constructor
  · intro i
    by_cases hi : i = v
    · subst i; exact hv
    obtain ⟨N,ho,h1,hn⟩ := kpTrace_local_right_level (hl i) (hk i)
    filter_upwards [ho.mem_nhds h1] with k h x g
    rw [hf i hi]
    exact hn g k h
  · filter_upwards [ht,eventually_cofinite_ne v] with i h hi k hk x g
    rw [hf i hi]
    exact h k hk g

private theorem HasLocalRightLevels.neighborhoods (h : HasLocalRightLevels J f)
    (ho : ∀ᶠ i in cofinite, IsOpen (J i : Set (G i))) :
    ∃ N : ∀ i, Set (G i), (∀ i, IsOpen (N i)) ∧ (∀ i, 1 ∈ N i) ∧
      (∀ᶠ i in cofinite, (J i : Set (G i)) ⊆ N i) ∧
      ∀ i, ∀ k ∈ N i, ∀ x g, f x i (g*k) = f x i g := by
  let N (i : ι) := interior {k : G i | ∀ x g, f x i (g*k) = f x i g}
  refine ⟨N,fun _ => isOpen_interior,fun i => mem_interior_iff_mem_nhds.mpr (h.1 i),?_,
    fun _ _ hk => interior_subset hk⟩
  filter_upwards [ho,h.2] with i hi he
  exact interior_maximal (fun k hk => he k hk) hi
end

private theorem cofinite_sum {ι ι' : Type} [Finite ι'] {P : ι ⊕ ι' → Prop}
    (h : ∀ᶠ i in cofinite, P (.inl i)) : ∀ᶠ w in cofinite, P w := by
  apply eventually_cofinite.mpr
  apply (((eventually_cofinite.mp h).image Sum.inl).union (Set.finite_range Sum.inr)).subset
  rintro (i|i) hi
  · exact Or.inl ⟨i,hi,rfl⟩
  · exact Or.inr ⟨i,rfl⟩

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => Global.FinitePlace K
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r

theorem finiteLinearTensor_level {f : X → ∀ v : Global.FinitePlace K,
    GeneralLinear r (KTheory.placeCompletion K (.inl v)) → ℂ}
    (h : HasLocalRightLevels (fun v : W => J (.inl v)) f) :
    HasCommonRightLevel (fun x => finiteLinearTensor (f x)) := by
  have := finiteAdelicGL_nonarchimedeanGroup K r
  apply HasCommonRightLevel.of_eventually (fun _ h => NonarchimedeanGroup.is_nonarchimedean _ h)
  obtain ⟨N,ho,h1,hs,he⟩ := h.neighborhoods
    (Sum.inl_injective.tendsto_cofinite.eventually ((kpTrace_compact_open_levels (K := K) n r).mono
      fun _ hi => hi.2))
  let M : ∀ w : V, Set ((L) w) := fun w => match w with
    | .inl v => N v
    | .inr _ => Set.univ
  have hm : ∀ w, IsOpen (M w) := by rintro (v|v); exact ho v; exact isOpen_univ
  have he' : ∀ᶠ w in cofinite, (J w : Set ((L) w)) ⊆ M w := cofinite_sum hs
  have hb := RestrictedProduct.isOpen_coordinateBox M hm he'
  let p := (Q).symm.toMonoidHom.comp (AdelicGL.ofFinite K r).toMonoidHom
  have hc : Continuous p := (Q).symm.continuous.comp (AdelicGL.ofFinite K r).continuous
  have hi : p 1 ∈ RestrictedProduct.coordinateBox M := by
    rw [map_one]
    rintro (v|v)
    · exact h1 v
    · exact mem_univ _
  filter_upwards [(hb.preimage hc).mem_nhds hi] with k hk x g
  apply finprod_congr
  intro v
  rw [map_mul,map_mul]
  exact he v _ (hk (.inl v)) x _

variable {A : Type} [CommGroup A] (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
  [Finite A] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (ho : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hp : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
local notation "E" => fun w => (D.localCocycle w).Extension
local notation "B" => kpFiniteAdelicCover D

include ho hp in
theorem finiteCoverTensor_level {ε : A →* ℂˣ}
    {u : X → ∀ w : KTheory.NumberFieldPlace K, (D.localCocycle w).Extension → ℂ}
    (hu : ∀ x, D.IsGenuineLocalFactors ε⁻¹ (u x))
    (h : HasLocalRightLevels (fun v : W => D.liftedLevel (.inl v)) (fun x v => u x (.inl v))) :
    letI := D.adelicTopology
    HasCommonRightLevel (fun x => finiteCoverTensor D ε⁻¹ (fun v => u x (.inl v))) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup ho
  have := finiteAdelicGL_nonarchimedeanGroup K r
  have hf := finiteProjection_cover D ho hp
  have := hf.locallyCompactSpace
  apply HasCommonRightLevel.of_eventually
    (fun _ h => exists_openSubgroup_subset_of_isLocalHomeomorph _ hf.isLocalHomeomorph h)
  obtain ⟨N,hn,h1,hs,he⟩ := h.neighborhoods (Sum.inl_injective.tendsto_cofinite.eventually ho)
  choose U huO hu1 hu' using fun v : I => exists_isOpen_eq_one_of_right_eq_one D hp (.inr v)
  let M : ∀ w : V, Set ((E) w) := fun w => match w with
    | .inl v => N v
    | .inr v => U v
  have hm : ∀ w, IsOpen (M w) := by rintro (v|v); exact hn v; exact huO v
  have he' : ∀ᶠ w in cofinite, (D.liftedLevel w : Set ((E) w)) ⊆ M w := cofinite_sum hs
  let Z : Set D.RestrictedLocalCovers := RestrictedProduct.coordinateBox M
  have hz : IsOpen Z := RestrictedProduct.isOpen_coordinateBox M hm he'
  have hw := (D.coverMap_isOpenQuotientMap ho).isOpenMap Z hz
  have hi : (1 : B).val ∈ D.coverMap '' Z := by
    refine ⟨1,?_,map_one _⟩
    rintro (v|v)
    · exact h1 v
    · exact hu1 v
  filter_upwards [(hw.preimage (continuous_subtype_val (p := fun k => k ∈ B))).mem_nhds hi]
    with k hk x g
  obtain ⟨z,hz',hz⟩ := hk
  have hinf (v : I) : z (.inr v) = 1 := by
    apply hu' v _ (hz' (.inr v))
    rw [← kpAdelicGLEval_projection_coverMap D z, hz, ← ofFinite_finiteProjection D k,
      finiteCoord_infinite]
  rw [← finiteCoverExtension_eval D (hu x), ← finiteCoverExtension_eval D (hu x),
    Subgroup.coe_mul, ← hz, ← (D.coverMap_surjective g.val).choose_spec, ← map_mul,
    (finiteCoverExtension_genuine D (hu x)).restrictedTensor_coverMap,
    (finiteCoverExtension_genuine D (hu x)).restrictedTensor_coverMap]
  apply finprod_congr
  rintro (v|v)
  · exact he v _ (hz' (.inl v)) x _
  · rw [RestrictedProduct.mul_apply, hinf, mul_one]

end Langlands.KazhdanPatterson.KPArchRadial
