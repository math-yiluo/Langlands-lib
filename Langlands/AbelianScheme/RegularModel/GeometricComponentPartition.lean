import Langlands.AlgebraicGeometry.GenericPointAvoidance
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Reduction
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! # Irreducible components after extension of the ground field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.GenericPointAvoidance in
private theorem componentPartition
    {Y Z : Scheme.{u}} (p : Z ⟶ Y)
    {I : Type*} (e : I ≃ ↥(irreducibleComponents Y))
    (C : I → Scheme.{u}) (g : ∀ i, C i ⟶ Z) [∀ i, IsClosedImmersion (g i)]
    (hrange : ∀ i, Set.range (g i) = p ⁻¹' (e i).1)
    (hp : ∀ {z : Z}, z ∈ genericPoints Z → p z ∈ genericPoints Y)
    (hC : ∀ i {z : C i}, z ∈ genericPoints (C i) → IsGenericPoint (p (g i z)) (e i).1) :
    ∃ E : (Σ i, ↥(irreducibleComponents (C i))) ≃ ↥(irreducibleComponents Z),
      ∀ i (T : irreducibleComponents (C i)), (E ⟨i, T⟩).1 = g i '' T.1 := by
  have hforward (i : I) (z : genericPoints (C i)) : g i z.1 ∈ genericPoints Z := by
    apply mem_genericPoints_iff.mpr
    intro y hy
    have hgen : p (g i z.1) ∈ genericPoints Y := by
      change closure ({p (g i z.1)} : Set Y) ∈ irreducibleComponents Y
      rw [(hC i z.2).def]
      exact (e i).2
    have heq : p y = p (g i z.1) := mem_genericPoints_iff.mp hgen _ (hy.map p.continuous)
    have hy' : y ∈ Set.range (g i) := by
      rw [hrange]
      change p y ∈ (e i).1
      rw [heq]
      exact (hC i z.2).mem
    obtain ⟨y', rfl⟩ := hy'
    exact congrArg (g i) (mem_genericPoints_iff.mp z.2 _
      ((g i).isEmbedding.isInducing.specializes_iff.mp hy))
  let F : (Σ i, ↥(genericPoints (C i))) → ↥(genericPoints Z) :=
    fun ⟨i, z⟩ ↦ ⟨g i z.1, hforward i z⟩
  have hFinj : Function.Injective F := by
    rintro ⟨i, z⟩ ⟨j, z'⟩ h
    have h' : g i z.1 = g j z'.1 := congrArg Subtype.val h
    have hbase : p (g i z.1) = p (g j z'.1) := congrArg p h'
    have he : i = j := e.injective (Subtype.ext
      ((hC i z.2).def.symm.trans ((congrArg (fun y : Y ↦ closure {y}) hbase).trans (hC j z'.2).def)))
    subst j
    have he' : z = z' := Subtype.ext ((g i).isEmbedding.injective h')
    subst z'
    rfl
  have hFsurj : Function.Surjective F := by
    intro z
    let c := genericPoints.component ⟨p z.1, hp z.2⟩
    let i := e.symm c
    have hr : z.1 ∈ Set.range (g i) := by
      rw [hrange]
      change p z.1 ∈ (e i).1
      rw [show e i = c from e.apply_symm_apply c]
      exact subset_closure (Set.mem_singleton _)
    obtain ⟨y, hy⟩ := hr
    have hygen : y ∈ genericPoints (C i) := by
      apply mem_genericPoints_iff.mpr
      intro y' hy'
      apply (g i).isEmbedding.injective
      apply mem_genericPoints_iff.mp (hy.symm ▸ z.2)
      exact hy'.map (g i).continuous
    exact ⟨⟨i, ⟨y, hygen⟩⟩, Subtype.ext hy⟩
  let E := (Equiv.sigmaCongrRight (fun i ↦ (genericPoints.equiv (α := C i)).symm)).trans
    ((Equiv.ofBijective F ⟨hFinj, hFsurj⟩).trans (genericPoints.equiv (α := Z)))
  refine ⟨E, fun i T ↦ ?_⟩
  let η := genericPoints.ofComponent T
  change closure ({g i η.1} : Set Z) = g i '' T.1
  rw [← (genericPoints.isGenericPoint_ofComponent T).def,
    ← (g i).isClosedEmbedding.closure_image_eq, Set.image_singleton]

open Langlands.AlgebraicGeometry.GenericPointAvoidance in
private theorem genericPoint_reduction_image {X : Scheme.{u}}
    (z : X.nilradical.subscheme) (hz : z ∈ genericPoints X.nilradical.subscheme) :
    X.nilradical.subschemeι z ∈ genericPoints X := by
  let a := X.homeomorphNilradicalSubscheme
  change a z ∈ genericPoints X
  apply mem_genericPoints_iff.mpr
  intro y hy
  have h' : a.symm y ⤳ z := by simpa only [a.symm_apply_apply] using hy.map a.symm.continuous
  exact (a.apply_symm_apply y).symm.trans (congrArg a (mem_genericPoints_iff.mp hz _ h'))

open Langlands.AlgebraicGeometry.GenericPointAvoidance in
/-- The irreducible components of a reduced scalar extension are partitioned
by their image components in the original scheme. The partition is realized by
the reductions of the scalar extensions of the original reduced components. -/
theorem exists_reduced_fieldExtension_component_partition
    (k L : Type u) [Field k] [Field L] [Algebra k L] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) {I : Type*} (e : I ≃ ↥(irreducibleComponents Y))
    (C : I → Scheme.{u}) (f : ∀ i, C i ⟶ Y)
    (hf : ∀ i, IsClosedImmersion (f i)) (hC : ∀ i, IsIntegral (C i))
    (hR : ∀ i, Set.range (f i) = (e i).1) :
    let b := Spec.algebraMap k L
    let Z := pullback p b
    let q := Z.nilradical.subschemeι ≫ pullback.snd p b
    let X (i : I) := pullback (f i ≫ p) b
    let qᵢ (i : I) := (X i).nilradical.subschemeι ≫ pullback.snd (f i ≫ p) b
    ∃ (g : ∀ i, (X i).nilradical.subscheme ⟶ Z.nilradical.subscheme)
      (E : (Σ i, ↥(irreducibleComponents ((X i).nilradical.subscheme))) ≃
        ↥(irreducibleComponents Z.nilradical.subscheme)),
      (∀ i, IsClosedImmersion (g i)) ∧ (∀ i, g i ≫ q = qᵢ i) ∧
        ∀ i (T : irreducibleComponents ((X i).nilradical.subscheme)),
          (E ⟨i, T⟩).1 = g i '' T.1 := by
  let b := Spec.algebraMap k L
  let Z := pullback p b
  let a := pullback.fst p b
  let q := pullback.snd p b
  let r := Z.nilradical.subschemeι
  let X (i : I) := pullback (f i ≫ p) b
  let aᵢ (i : I) := pullback.fst (f i ≫ p) b
  let qᵢ (i : I) := pullback.snd (f i ≫ p) b
  let rᵢ (i : I) := (X i).nilradical.subschemeι
  let : ∀ i, IsClosedImmersion (f i) := hf
  let : ∀ i, IsIntegral (C i) := hC
  let : ∀ i, IsReduced (X i).nilradical.subscheme := fun i ↦ isReduced_nilradical_subscheme (X i)
  let : Flat b := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hZ : IsPullback a q p b := IsPullback.of_hasPullback p b
  have hX (i : I) : IsPullback (aᵢ i) (qᵢ i) (f i ≫ p) b :=
    IsPullback.of_hasPullback (f i ≫ p) b
  let d (i : I) := hZ.lift (aᵢ i ≫ f i) (qᵢ i) (by rw [Category.assoc, (hX i).w])
  have hd (i : I) : IsPullback (aᵢ i) (d i) (f i) a := (hX i).of_bot' hZ
  have hdq (i : I) : d i ≫ q = qᵢ i := hZ.lift_snd _ _ _
  let g (i : I) := (rᵢ i ≫ d i).liftNilradical
  have hg (i : I) : g i ≫ r = rᵢ i ≫ d i := Scheme.Hom.liftNilradical_subschemeι _
  let : ∀ i, IsClosedImmersion (d i) := fun i ↦
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (hd i) (hf i)
  have hgclosed (i : I) : IsClosedImmersion (g i) := by
    let : IsClosedImmersion (g i ≫ r) := (hg i).symm ▸ inferInstanceAs (IsClosedImmersion (rᵢ i ≫ d i))
    exact IsClosedImmersion.of_comp_isClosedImmersion (g i) r
  let : ∀ i, IsClosedImmersion (g i) := hgclosed
  have hrange_d (i : I) : Set.range (d i) = a ⁻¹' (e i).1 := by
    rw [range_eq_range_of_surjective (d i) (pullback.snd (f i) a)
      (hd i).isoPullback.hom (hd i).isoPullback_hom_snd, Scheme.Pullback.range_snd, hR]
  have hrange_g (i : I) : Set.range (g i) = (r ≫ a) ⁻¹' (e i).1 := by
    ext z
    change z ∈ Set.range (g i) ↔ a (r z) ∈ (e i).1
    rw [← show r z ∈ Set.range (d i) ↔ a (r z) ∈ (e i).1 by rw [hrange_d]; rfl]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨rᵢ i x, congrArg (fun u : (X i).nilradical.subscheme ⟶ Z ↦ u x) (hg i).symm⟩
    · rintro ⟨x, hx⟩
      obtain ⟨x', hx'⟩ := (X i).homeomorphNilradicalSubscheme.surjective x
      refine ⟨x', r.isEmbedding.injective ?_⟩
      change (g i ≫ r) x' = r z
      rw [hg]
      exact (congrArg (d i) hx').trans hx
  let : Flat a := MorphismProperty.of_isPullback (P := @Flat) hZ.flip inferInstance
  let : ∀ i, Flat (aᵢ i) := fun i ↦ MorphismProperty.of_isPullback (P := @Flat) (hX i).flip inferInstance
  have hpgen {z : Z.nilradical.subscheme} (hz : z ∈ genericPoints Z.nilradical.subscheme) :
      (r ≫ a) z ∈ genericPoints Y := mem_genericPoints_of_flat a (genericPoint_reduction_image z hz)
  have hCgen (i : I) {z : (X i).nilradical.subscheme}
      (hz : z ∈ genericPoints ((X i).nilradical.subscheme)) :
      IsGenericPoint ((r ≫ a) (g i z)) (e i).1 := by
    have hy := mem_genericPoints_of_flat (aᵢ i) (genericPoint_reduction_image z hz)
    have he : aᵢ i (rᵢ i z) = genericPoint (C i) :=
      (mem_genericPoints_iff.mp hy _ (genericPoint_specializes _)).symm
    have hcomp : g i ≫ r ≫ a = rᵢ i ≫ aᵢ i ≫ f i := by
      rw [← Category.assoc, hg, Category.assoc, ← (hd i).w]
    have hz' : (r ≫ a) (g i z) = f i (genericPoint (C i)) := by
      change (g i ≫ r ≫ a) z = _
      rw [hcomp]
      exact congrArg (f i) he
    rw [hz']
    have h := (genericPoint_spec (C i)).image (f i).continuous
    rw [Set.image_univ, (f i).isClosedEmbedding.isClosed_range.closure_eq, hR] at h
    exact h
  obtain ⟨E, hE⟩ := componentPartition (r ≫ a) e
    (fun i ↦ (X i).nilradical.subscheme) g hrange_g hpgen hCgen
  refine ⟨g, E, hgclosed, fun i ↦ ?_, hE⟩
  change g i ≫ r ≫ q = rᵢ i ≫ qᵢ i
  rw [← Category.assoc, hg, Category.assoc, hdq]

end Langlands.AbelianScheme
