import Langlands.Covering.KazhdanPatterson.AdelicTopology
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL
import Langlands.Covering.GenuineAutomorphicForms

/-! # Neighbourhoods of the identity in the adelic cover and the lifted levels -/

namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

noncomputable section

open Filter Function Set Topology
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData K A)

/-- The families of the restricted product of the local covers that lie in the lifted level at
every place and are the identity at the places of `S`. -/
def levelFamiliesAway (S : Set ι) : Subgroup D.RestrictedLocalCovers where
  carrier := {x | (∀ i, x i ∈ D.liftedLevel i) ∧ ∀ i ∈ S, x i = 1}
  one_mem' := by
    show (∀ i, (1 : D.RestrictedLocalCovers) i ∈ D.liftedLevel i) ∧
      ∀ i ∈ S, (1 : D.RestrictedLocalCovers) i = 1
    exact ⟨fun i => (D.liftedLevel i).one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    show (∀ i, x i * y i ∈ D.liftedLevel i) ∧ ∀ i ∈ S, x i * y i = 1
    refine ⟨fun i => (D.liftedLevel i).mul_mem (hx i) (hy i), fun i hi => ?_⟩
    rw [hx' i hi, hy' i hi, one_mul]
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    show (∀ i, (x i)⁻¹ ∈ D.liftedLevel i) ∧ ∀ i ∈ S, (x i)⁻¹ = 1
    refine ⟨fun i => (D.liftedLevel i).inv_mem (hx i), fun i hi => ?_⟩
    rw [hx' i hi, inv_one]

theorem mem_levelFamiliesAway_iff {S : Set ι} {x : D.RestrictedLocalCovers} :
    x ∈ D.levelFamiliesAway S ↔ (∀ i, x i ∈ D.liftedLevel i) ∧ ∀ i ∈ S, x i = 1 :=
  Iff.rfl

/-- The lift to the adelic cover of the product of the levels at the places outside `S`: the
image under `D.coverMap` of `D.levelFamiliesAway S`. -/
def liftedLevelAway (S : Set ι) : Subgroup D.cocycle.Extension :=
  (D.levelFamiliesAway S).map D.coverMap

theorem mem_liftedLevelAway_iff {S : Set ι} {y : D.cocycle.Extension} :
    y ∈ D.liftedLevelAway S ↔ ∃ x : D.RestrictedLocalCovers,
      (∀ i, x i ∈ D.liftedLevel i) ∧ (∀ i ∈ S, x i = 1) ∧ D.coverMap x = y := by
  simp only [liftedLevelAway, Subgroup.mem_map, mem_levelFamiliesAway_iff, and_assoc]

variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]

/-- Every neighbourhood of the identity in the restricted product of the local covers contains
every family that lies in the lifted levels at all places and is trivial on some fixed finite
set of places. -/
theorem exists_finset_forall_mem_of_mem_nhds_one {U : Set D.RestrictedLocalCovers}
    (hU : U ∈ 𝓝 (1 : D.RestrictedLocalCovers)) :
    ∃ S : Finset ι, ∀ x : D.RestrictedLocalCovers,
      (∀ i, x i ∈ D.liftedLevel i) → (∀ i ∈ S, x i = 1) → x ∈ U := by
  let L : ∀ i, Set (D.localCocycle i).Extension := fun i => D.liftedLevel i
  let s : (∀ i, L i) → D.RestrictedLocalCovers := RestrictedProduct.structureMap _ L cofinite
  have hs : Continuous s := RestrictedProduct.isEmbedding_structureMap.continuous
  let y₀ : ∀ i, L i := fun i => ⟨1, (D.liftedLevel i).one_mem⟩
  have hy₀ : s y₀ = 1 := by apply RestrictedProduct.ext; intro i; rfl
  have hV : s ⁻¹' U ∈ 𝓝 y₀ := hs.continuousAt.preimage_mem_nhds (by rwa [hy₀])
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, hIt⟩ := hV
  refine ⟨hI.toFinset, fun x hx hS => ?_⟩
  let y : ∀ i, L i := fun i => ⟨x i, hx i⟩
  have hy : y ∈ I.pi t := by
    intro i hi
    have hxi : x i = 1 := hS i (hI.mem_toFinset.mpr hi)
    have hyi : y i = y₀ i := Subtype.ext hxi
    rw [hyi]
    exact mem_of_mem_nhds (ht i)
  have hsy : s y = x := by apply RestrictedProduct.ext; intro i; rfl
  rw [← hsy]
  exact hIt hy

variable [Nonempty ι]

/-- The quotient map from the restricted product of the local covers is continuous for the
adelic topology. -/
theorem continuous_coverMap :
    @Continuous _ _ _ D.adelicTopology D.coverMap := by
  let := D.adelicTopology
  have h : (D.quotientCoverEquiv.symm ∘ D.coverMap) =
      (QuotientGroup.mk : D.RestrictedLocalCovers → D.RestrictedLocalCovers ⧸ D.coverMap.ker) := by
    funext x
    rw [comp_apply, MulEquiv.symm_apply_eq]
    rfl
  refine continuous_induced_rng.mpr ?_
  rw [h]
  exact continuous_quot_mk

/-- Every neighbourhood of the identity in the adelic cover contains the images of the families
that lie in the lifted levels at all places and are trivial on some fixed finite set of places. -/
theorem exists_finset_coverMap_mem_of_mem_nhds_one {U : Set D.cocycle.Extension}
    (hU : U ∈ @nhds _ D.adelicTopology 1) :
    ∃ S : Finset ι, ∀ x : D.RestrictedLocalCovers,
      (∀ i, x i ∈ D.liftedLevel i) → (∀ i ∈ S, x i = 1) → D.coverMap x ∈ U := by
  let := D.adelicTopology
  have hV : D.coverMap ⁻¹' U ∈ 𝓝 (1 : D.RestrictedLocalCovers) :=
    D.continuous_coverMap.continuousAt.preimage_mem_nhds (by rwa [map_one])
  exact D.exists_finset_forall_mem_of_mem_nhds_one hV

/-- Every neighbourhood of the identity in the adelic cover contains the lift of the product of
the levels at the places outside some finite set. -/
theorem exists_finset_liftedLevelAway_subset_of_mem_nhds_one {U : Set D.cocycle.Extension}
    (hU : U ∈ @nhds _ D.adelicTopology 1) :
    ∃ S : Finset ι, (D.liftedLevelAway (S : Set ι) : Set D.cocycle.Extension) ⊆ U := by
  obtain ⟨S, hS⟩ := D.exists_finset_coverMap_mem_of_mem_nhds_one hU
  refine ⟨S, fun y hy => ?_⟩
  obtain ⟨x, hx, h1, rfl⟩ := D.mem_liftedLevelAway_iff.mp hy
  exact hS x hx h1

section NumberField

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- For the tame levels of a number field, which are trivial at the infinite places, the image in
`GL_r(𝔸)` of a family lying in the lifted levels has trivial archimedean component. -/
theorem infinite_kpNumberFieldAdelicProjection_coverMap {x : D.RestrictedLocalCovers}
    (hx : ∀ v, x v ∈ D.liftedLevel v) :
    AdelicGL.infinite K r (kpNumberFieldAdelicProjection D (D.coverMap x)) = 1 := by
  have hw : ∀ w, (x (.inr w)).right = 1 := by
    intro w
    have h := ((D.mem_liftedLevel_iff _ _).mp (hx (.inr w))).2
    simpa [adelicTameLinearLevel, kpNumberFieldTamePlaces] using h
  apply Units.ext
  apply Matrix.ext
  intro a b
  funext w
  change (kpNumberFieldAdelicProjection D (D.coverMap x) a b).1 w =
    (1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing K)) a b w
  rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicLinearHomeomorph_apply]
  change (D.coverMap x).right (.inr w) a b = _
  rw [D.coverMap_right_apply, hw w, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]

/-- A function of finite level on the adelic cover of `GL_r` with the tame levels is right
invariant under the images of the families that lie in the lifted levels at all places and are
trivial on some fixed finite set of places. -/
theorem exists_finset_forall_mul_coverMap_eq_of_hasFiniteLevel {φ : D.cocycle.Extension → ℂ}
    (hφ : letI := D.adelicTopology; HasFiniteLevel (kpNumberFieldAdelicProjection D) φ) :
    ∃ S : Finset (KTheory.NumberFieldPlace K), ∀ x : D.RestrictedLocalCovers,
      (∀ v, x v ∈ D.liftedLevel v) → (∀ v ∈ S, x v = 1) →
        ∀ e, φ (e * D.coverMap x) = φ e := by
  obtain ⟨S, hS⟩ := D.exists_finset_coverMap_mem_of_mem_nhds_one hφ
  exact ⟨S, fun x hx h1 => hS x hx h1 (D.infinite_kpNumberFieldAdelicProjection_coverMap hx)⟩

/-- A function of finite level on the adelic cover of `GL_r` with the tame levels is right
invariant under the lift of the product of the levels at the places outside some finite set. -/
theorem exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel
    {φ : D.cocycle.Extension → ℂ}
    (hφ : letI := D.adelicTopology; HasFiniteLevel (kpNumberFieldAdelicProjection D) φ) :
    ∃ S : Finset (KTheory.NumberFieldPlace K),
      ∀ y ∈ D.liftedLevelAway (S : Set (KTheory.NumberFieldPlace K)), ∀ e, φ (e * y) = φ e := by
  obtain ⟨S, hS⟩ := D.exists_finset_forall_mul_coverMap_eq_of_hasFiniteLevel hφ
  refine ⟨S, fun y hy => ?_⟩
  obtain ⟨x, hx, h1, rfl⟩ := D.mem_liftedLevelAway_iff.mp hy
  exact hS x hx h1

end NumberField

end

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
