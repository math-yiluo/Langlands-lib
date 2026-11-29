import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Local charts and cofinite level changes for restricted products -/

namespace RestrictedProduct

open Filter Set Topology
open scoped RestrictedProduct

variable {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)]
  {A B : ∀ i, Set (R i)}

/-- The points of a restricted product lying in the indicated set at every place. -/
def coordinateBox (U : ∀ i, Set (R i)) : Set (Πʳ i, [R i, A i]) :=
  {x | ∀ i, x i ∈ U i}

/-- Open coordinate sets give an open restricted product box if they contain the
restricted levels outside a finite set. -/
theorem isOpen_coordinateBox (U : ∀ i, Set (R i)) (hU : ∀ i, IsOpen (U i))
    (hA : ∀ᶠ i in cofinite, A i ⊆ U i) : IsOpen (coordinateBox (A := A) U) := by
  simp_rw +instances [topologicalSpace_eq_iSup cofinite, isOpen_iSup_iff, isOpen_coinduced]
  intro S hS
  let T : Set ι := {i | A i ⊆ U i}
  have hT : T ∈ cofinite := hA
  have hfin : (S ∩ T)ᶜ.Finite := mem_cofinite.mp (inter_mem (le_principal_iff.mp hS) hT)
  have heq :
      inclusion R A hS ⁻¹' coordinateBox (A := A) U =
        ((↑) : (Πʳ i, [R i, A i]_[𝓟 S]) → Π i, R i) ⁻¹' ((S ∩ T)ᶜ.pi U) := by
    ext x
    change (∀ i, x i ∈ U i) ↔ ∀ i ∈ (S ∩ T)ᶜ, x i ∈ U i
    refine ⟨fun h i _ => h i, fun h i => ?_⟩
    by_cases hi : i ∈ S ∩ T
    · exact hi.2 ((eventually_principal.mp x.eventually) i hi.1)
    · exact h i hi
  rw [heq]
  exact (isOpen_set_pi hfin (fun i _ => hU i)).preimage continuous_coe

variable (U : ∀ i, Set (R i)) (hA : ∀ᶠ i in cofinite, U i ⊆ A i)

private def coordinateBoxMap (x : ∀ i, U i) : Πʳ i, [R i, A i] :=
  ⟨fun i => x i, hA.mono fun i hi => hi (x i).property⟩

private theorem continuous_coordinateBoxMap : Continuous (coordinateBoxMap U hA) := by
  let T : Set ι := {i | U i ⊆ A i}
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr hA
  let f (x : ∀ i, U i) : Πʳ i, [R i, A i]_[𝓟 T] :=
    ⟨fun i => x i, eventually_principal.mpr fun i hi => hi (x i).property⟩
  have hf : Continuous f := continuous_rng_of_principal.mpr
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  exact (continuous_inclusion hT).comp hf

/-- A restricted product box has the product topology on its coordinate sets when
the coordinate sets lie in the restricted levels outside a finite set. -/
def coordinateBoxHomeomorph : (∀ i, U i) ≃ₜ coordinateBox (A := A) U where
  toFun x := ⟨coordinateBoxMap U hA x, fun i => (x i).property⟩
  invFun x i := ⟨x.val i, x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_coordinateBoxMap U hA).subtype_mk _
  continuous_invFun := continuous_pi fun i =>
    (continuous_eval i |>.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coordinateBoxHomeomorph_apply (x : ∀ i, U i) (i : ι) :
    (coordinateBoxHomeomorph U hA x).val i = x i := rfl

/-- Cofinitely equal levels give the same restricted product topology on the same families. -/
def changeLevelsHomeomorph (h : ∀ᶠ i in cofinite, A i = B i) :
    (Πʳ i, [R i, A i]) ≃ₜ (Πʳ i, [R i, B i]) where
  toFun := RestrictedProduct.map (fun _ => id) (h.mono fun _ hi => hi ▸ mapsTo_id _)
  invFun := RestrictedProduct.map (fun _ => id) (h.mono fun _ hi => hi.symm ▸ mapsTo_id _)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := mapAlong_continuous R R id tendsto_id (fun _ => id)
    (h.mono fun _ hi => hi ▸ mapsTo_id _) (fun _ => continuous_id)
  continuous_invFun := mapAlong_continuous R R id tendsto_id (fun _ => id)
    (h.mono fun _ hi => hi.symm ▸ mapsTo_id _) (fun _ => continuous_id)

section Groups

variable [∀ i, Group (R i)] (K : ∀ i, Subgroup (R i))

private noncomputable def openLevels (i : ι) : Subgroup (R i) := by
  classical
  exact if IsOpen (K i : Set (R i)) then K i else ⊤

private theorem openLevels_isOpen (i : ι) : IsOpen (openLevels K i : Set (R i)) := by
  classical
  unfold openLevels
  split_ifs with hi
  · exact hi
  · simpa only [Subgroup.coe_top] using isOpen_univ

private theorem eventually_eq_openLevels (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (R i))) :
    ∀ᶠ i in cofinite, (K i : Set (R i)) = openLevels K i :=
  hK.mono fun i hi => by classical simp [openLevels, hi]

variable [∀ i, IsTopologicalGroup (R i)]

/-- Cofinitely open levels suffice for the restricted product group topology. -/
theorem isTopologicalGroup_of_eventually_open (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (R i))) :
    IsTopologicalGroup (Πʳ i, [R i, K i]) := by
  let : Fact (∀ i, IsOpen (openLevels K i : Set (R i))) := ⟨openLevels_isOpen K⟩
  let e := changeLevelsHomeomorph (eventually_eq_openLevels K hK)
  let f : (Πʳ i, [R i, K i]) →* (Πʳ i, [R i, openLevels K i]) := {
    toFun := e
    map_one' := by ext i; rfl
    map_mul' x y := by ext i; rfl }
  exact e.isInducing.isTopologicalGroup f

/-- Cofinitely compact open levels suffice for local compactness of a restricted product. -/
theorem locallyCompactSpace_of_eventually_compact_open [∀ i, LocallyCompactSpace (R i)]
    (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (R i)) ∧ IsCompact (K i : Set (R i))) :
    LocallyCompactSpace (Πʳ i, [R i, K i]) := by
  let : Fact (∀ i, IsOpen (openLevels K i : Set (R i))) := ⟨openLevels_isOpen K⟩
  let e := changeLevelsHomeomorph (eventually_eq_openLevels K (hK.mono fun _ h => h.1))
  apply e.locallyCompactSpace_iff.mpr
  apply locallyCompactSpace_of_group
  exact hK.mono fun i hi => by classical simpa [openLevels, hi.1] using hi.2

end Groups

end RestrictedProduct
