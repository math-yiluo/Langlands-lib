import Langlands.GroupTheory.RestrictedProductLocalCharts
import Mathlib.Topology.IsLocalHomeomorph

/-! # Local homeomorphisms of restricted products -/

namespace RestrictedProduct

open Filter Set Topology
open scoped RestrictedProduct

variable {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)}
  (φ : ∀ i, X i → Y i)

/-- Componentwise embeddings give a homeomorphism onto the image box when the source and
image coordinate sets lie in their respective levels outside finite sets. -/
noncomputable def coordinateBoxImageHomeomorph (U : ∀ i, Set (X i))
    (hφ : ∀ i, IsEmbedding ((U i).domRestrict (φ i)))
    (hUA : ∀ᶠ i in cofinite, U i ⊆ A i) (hUB : ∀ᶠ i in cofinite, φ i '' U i ⊆ B i) :
    coordinateBox (A := A) U ≃ₜ coordinateBox (A := B) (fun i => φ i '' U i) :=
  (coordinateBoxHomeomorph U hUA).symm.trans <|
    (Homeomorph.piCongrRight fun i => (hφ i).toHomeomorph.trans <|
      Homeomorph.setCongr (by simp)) |>.trans
      (coordinateBoxHomeomorph (fun i => φ i '' U i) hUB)

@[simp]
theorem coordinateBoxImageHomeomorph_apply (U : ∀ i, Set (X i))
    (hφ : ∀ i, IsEmbedding ((U i).domRestrict (φ i)))
    (hUA : ∀ᶠ i in cofinite, U i ⊆ A i) (hUB : ∀ᶠ i in cofinite, φ i '' U i ⊆ B i)
    (x : coordinateBox (A := A) U) (i : ι) :
    (coordinateBoxImageHomeomorph φ U hφ hUA hUB x).val i = φ i (x.val i) := rfl

/-- A restricted product of local homeomorphisms is a local homeomorphism if the local maps
restrict to bijections on cofinitely many open levels. -/
theorem map_isLocalHomeomorph (hφ : ∀ i, IsLocalHomeomorph (φ i))
    (hMaps : ∀ᶠ i in cofinite, MapsTo (φ i) (A i) (B i))
    (hLevels : ∀ᶠ i in cofinite, IsOpen (A i) ∧ InjOn (φ i) (A i) ∧ φ i '' A i = B i) :
    IsLocalHomeomorph (RestrictedProduct.map φ hMaps) := by
  classical
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  choose e hex he using fun i => hφ i (x i)
  let good (i : ι) := (IsOpen (A i) ∧ InjOn (φ i) (A i) ∧ φ i '' A i = B i) ∧ x i ∈ A i
  let U (i : ι) := if good i then A i else (e i).source
  have hgood : ∀ᶠ i in cofinite, good i := hLevels.and x.eventually
  have hU (i : ι) : IsOpen (U i) := by
    unfold U
    split_ifs with hi
    · exact hi.1.1
    · exact (e i).open_source
  have hx (i : ι) : x i ∈ U i := by
    unfold U
    split_ifs with hi
    · exact hi.2
    · exact hex i
  have hφU (i : ι) : IsOpenEmbedding ((U i).domRestrict (φ i)) := by
    by_cases hi : good i
    · rw [show U i = A i from ite_eq_left hi]
      exact IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((hφ i).continuous.comp continuous_subtype_val)
        (Set.injOn_iff_injective.mp hi.1.2.1)
        ((hφ i).isOpenMap.comp hi.1.1.isOpenMap_subtype_val)
    · rw [show U i = (e i).source from ite_eq_right hi, he i]
      exact (e i).isOpenEmbedding_restrict
  let V (i : ι) := φ i '' U i
  have hV (i : ι) : IsOpen (V i) := (hφ i).isOpenMap _ (hU i)
  have hUA : ∀ᶠ i in cofinite, U i = A i :=
    hgood.mono fun i hi => ite_eq_left hi
  have hVB : ∀ᶠ i in cofinite, V i = B i :=
    hgood.mono fun i hi => by simpa only [V, U, ite_eq_left hi] using hi.1.2.2
  have hUbox := isOpen_coordinateBox U hU (hUA.mono fun _ hi => hi.symm.subset)
  have hVbox := isOpen_coordinateBox V hV (hVB.mono fun _ hi => hi.symm.subset)
  refine ⟨coordinateBox U, hUbox.mem_nhds hx, ?_⟩
  let E := coordinateBoxImageHomeomorph φ U (fun i => (hφU i).toIsEmbedding)
    (hUA.mono fun _ hi => hi.subset) (hVB.mono fun _ hi => hi.subset)
  have hf : (coordinateBox U).domRestrict (RestrictedProduct.map φ hMaps) = Subtype.val ∘ E := by
    funext y
    apply RestrictedProduct.ext
    intro i
    rfl
  rw [hf]
  exact hVbox.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding

end RestrictedProduct
