import Langlands.Global.AdelicLocalDensity

/-! # Restricted products in adelic descent -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj RestrictedProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Descent

open Global Global.AdelicGroupPoints

universe u

/-- Local subgroups giving a product neighbourhood of the adelic identity.
Uniform integrality is tested on every regular function. -/
structure Levels (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) where
  localGroup : ∀ i, Subgroup (PlaceGroupPoints F G i)
  isOpen : ∀ i, IsOpen (localGroup i : Set (PlaceGroupPoints F G i))
  integral : IsUniformlyIntegral F G localGroup
  neighbourhood : ∀ᶠ x in 𝓝 (1 : AdelicGroupPoints F G), ∀ i, atPlace F G i x ∈ localGroup i

namespace Levels

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (L : Levels F G)

/-- Restricted product with the given reference subgroups. -/
abbrev Product := Πʳ i, [PlaceGroupPoints F G i, L.localGroup i]

theorem adelic (x : L.Product) : IsAdelicFamily F G x := by
  intro a
  filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually x.2, L.integral a]
    with v hv ha using ha _ hv

/-- The level can be changed at finitely many places, including places
outside the set used for descent. -/
def modify (U : ∀ i, Subgroup (PlaceGroupPoints F G i))
    (ho : ∀ i, IsOpen (U i : Set (PlaceGroupPoints F G i)))
    (he : ∀ᶠ i in cofinite, U i = L.localGroup i) : Levels F G where
  localGroup := U
  isOpen := ho
  integral := L.integral.of_eventuallyEq he
  neighbourhood := by
    have h : ∀ᶠ x in 𝓝 (1 : AdelicGroupPoints F G),
        ∀ i ∈ {j | ¬ U j = L.localGroup j}, atPlace F G i x ∈ U i := by
      apply (eventually_all_finite (eventually_cofinite.mp he)).mpr
      intro i _
      exact ((ho i).preimage (atPlace F G i).continuous).mem_nhds
        (show atPlace F G i 1 ∈ U i by rw [map_one]; exact (U i).one_mem)
    filter_upwards [L.neighbourhood, h] with x hx h' i
    by_cases hi : U i = L.localGroup i
    · rw [hi]; exact hx i
    exact h' i hi

variable [IsAffine G.X.left]

instance productIsTopologicalGroup : IsTopologicalGroup L.Product := by
  let : Fact (∀ i, IsOpen (L.localGroup i : Set (PlaceGroupPoints F G i))) := ⟨L.isOpen⟩
  unfold Product
  infer_instance

/-- Assemble local points, using regular functions to construct an adelic point. -/
def assemble : L.Product →* AdelicGroupPoints F G where
  toFun x := glue F G x (L.adelic x)
  map_one' := by
    apply ext_atPlace F G
    intro i
    rw [atPlace_glue, map_one]
    rfl
  map_mul' x y := by
    apply ext_atPlace F G
    intro i
    rw [map_mul, atPlace_glue, atPlace_glue, atPlace_glue]
    rfl

@[simp] theorem atPlace_assemble (x : L.Product) (i : Place F) :
    atPlace F G i (L.assemble x) = x i := atPlace_glue F G x (L.adelic x) i

@[simp] theorem assemble_single [DecidableEq (Place F)] (i : Place F) (x : PlaceGroupPoints F G i) :
    L.assemble (RestrictedProduct.mulSingle L.localGroup i x) = ofPlace F G i x := by
  apply ext_atPlace F G
  intro j
  by_cases h : j = i
  · subst j
    rw [atPlace_assemble, RestrictedProduct.mulSingle_eq_same, atPlace_ofPlace_same]
  rw [atPlace_assemble, RestrictedProduct.mulSingle_eq_of_ne _ _ h,
    atPlace_ofPlace_of_ne F G i j h]

theorem injective : Function.Injective L.assemble := by
  intro x y h
  ext i
  rw [← L.atPlace_assemble x i, ← L.atPlace_assemble y i, h]

private def box : (∀ i, L.localGroup i) → L.Product :=
  RestrictedProduct.structureMap (PlaceGroupPoints F G)
    (fun i => (L.localGroup i : Set (PlaceGroupPoints F G i))) cofinite

omit [IsAffine G.X.left] in
private theorem box_one : L.box 1 = 1 := by ext; rfl

theorem continuous : Continuous L.assemble := by
  apply continuous_of_continuousAt_one
  have heq : 𝓝 (1 : L.Product) = map L.box (𝓝 1) := by
    rw [← L.box_one]
    exact RestrictedProduct.nhds_eq_map_structureMap L.isOpen _
  rw [ContinuousAt, heq, tendsto_map'_iff]
  exact L.integral.compactProductLift.continuous_lift.tendsto 1 |>.mono_right
    (by change 𝓝 (L.assemble (L.box 1)) ≤ 𝓝 (L.assemble 1); rw [L.box_one])

theorem isOpenMap : IsOpenMap L.assemble := by
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one]
  let P := fun x : AdelicGroupPoints F G => ∀ i, atPlace F G i x ∈ L.localGroup i
  let a : Subtype P := ⟨1, L.neighbourhood.self_of_nhds⟩
  let c : Subtype P → ∀ i, L.localGroup i := fun x i => ⟨atPlace F G i x.1, x.2 i⟩
  have hc : Continuous c := continuous_pi fun i =>
    ((atPlace F G i).continuous.comp continuous_subtype_val).subtype_mk _
  have hbox : Continuous L.box := (RestrictedProduct.isOpenEmbedding_structureMap L.isOpen).continuous
  have hd : Tendsto (L.box ∘ c) (𝓝 a) (𝓝 1) := by
    have ha : c a = 1 := funext fun i => Subtype.ext (map_one (atPlace F G i))
    simpa only [Function.comp_apply, ha, box_one] using (hbox.comp hc).tendsto a
  have h := Filter.map_mono (m := L.assemble) hd
  rw [Filter.map_map] at h
  have hid : L.assemble ∘ (L.box ∘ c) = (Subtype.val : Subtype P → _) := by
    funext x
    apply ext_atPlace F G
    intro i
    exact L.atPlace_assemble _ _
  rw [hid] at h
  exact (map_nhds_subtype_coe_eq_nhds a.2 L.neighbourhood).ge.trans h

/-- The image is open and contains the dense subgroup generated by all
one-place points. -/
theorem surjective : Function.Surjective L.assemble := by
  classical
  have ho : IsOpen (L.assemble.range : Set (AdelicGroupPoints F G)) := L.isOpenMap.isOpen_range
  have hd : Dense (L.assemble.range : Set (AdelicGroupPoints F G)) := by
    apply (dense_iSup_range_ofPlace F G).mono
    apply SetLike.coe_subset_coe.mpr
    refine iSup_le fun i => ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, L.assemble_single i x⟩
  intro y
  exact (L.assemble.range.isClosed_of_isOpen ho).closure_subset (hd y)

/-- The restricted product identification as topological groups. -/
def equivalence : L.Product ≃ₜ* AdelicGroupPoints F G where
  toMulEquiv := MulEquiv.ofBijective L.assemble ⟨L.injective, L.surjective⟩
  continuous_toFun := L.continuous
  continuous_invFun :=
    (Equiv.ofBijective L.assemble ⟨L.injective, L.surjective⟩).continuous_symm_iff.mpr L.isOpenMap

@[simp] theorem equivalence_symm_apply (x : AdelicGroupPoints F G) (i : Place F) :
    L.equivalence.symm x i = atPlace F G i x := by
  rw [← L.atPlace_assemble]
  exact congrArg (atPlace F G i) (L.equivalence.apply_symm_apply x)

end Levels

end Langlands.Stabilization.Descent
