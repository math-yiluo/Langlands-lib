import Langlands.Ngo.Hitchin.PointIdealCoordinates
import Langlands.Ngo.Hitchin.NormalizationComponentGeometry
import Langlands.AlgebraicGeometry.SmoothTargetComponentRestrictions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective

/-! # The multidegree equivalence for a reduced projective curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

namespace Multidegree
open Scheme.IdealSheafData

variable {k : Type u} [Field k] (Y : Over (Spec (.of k)))

/-- Generators whose coordinates are the negatives of the standard basis
give an inverse to the coordinate map. -/
private lemma lattice {G : Type*} [AddCommGroup G] {C : Type u} [Finite C]
    (d : C → G →+ ℤ) (a : C → G)
    (diag : ∀ c, d c (a c) = -1) (off : ∀ c e, c ≠ e → d c (a e) = 0)
    (gen : ∀ H : AddSubgroup G, (∀ c, a c ∈ H) → ∀ x, x ∈ H) :
    Function.Bijective (AddMonoidHom.pi d) := by
  classical
  let := Fintype.ofFinite C
  let b : (C → ℤ) →+ G := {
    toFun := fun z => ∑ c, -(z c) • a c
    map_zero' := by simp
    map_add' := by intro z w; simp only [Pi.add_apply, neg_add, add_smul, Finset.sum_add_distrib] }
  let D : G →+ (C → ℤ) := AddMonoidHom.pi d
  have hba (c : C) : b (D (a c)) = a c := by
    change ∑ e, -(d e (a c)) • a e = _
    rw [Finset.sum_eq_single c]
    · simp [diag]
    · intro e _ h
      simp [off e c h]
    · simp
  have hb : Function.LeftInverse b D := by
    intro l
    exact gen ((b.comp D).eqLocus (AddMonoidHom.id G)) hba l
  refine ⟨hb.injective, ?_⟩
  intro z
  refine ⟨b z, ?_⟩
  funext c
  change d c (∑ e, -(z e) • a e) = z c
  rw [map_sum, Finset.sum_eq_single c]
  · simp [map_zsmul, diag]
  · intro e _ h
    simp [map_zsmul, off c e h.symm]
  · simp

variable {Z : Scheme.{u}} [IsLocallyNoetherian Z] {ξ : Z ⟶ Y.left}

private lemma cover_component (U : Y.left.Opens) [IsIso (ξ ∣_ U)]
    (x : Y.left) (hx : x ∈ U) : ∃ c : _root_.ConnectedComponents Z,
      x ∈ Set.range ((componentOpen Z c).ι ≫ ξ) := by
  obtain ⟨z, hz⟩ := (ξ ∣_ U).surjective ⟨x, hx⟩
  refine ⟨.mk z.val, ⟨z.val, rfl⟩, ?_⟩
  exact (morphismRestrict_base_coe ξ U z).symm.trans (congrArg Subtype.val hz)

private lemma separate_components (U : Y.left.Opens) [IsIso (ξ ∣_ U)]
    {c e : _root_.ConnectedComponents Z} (h : c ≠ e) (z : componentScheme Z c)
    (hz : ((componentOpen Z c).ι ≫ ξ) z ∈ U) :
    ((componentOpen Z c).ι ≫ ξ) z ∉ Set.range ((componentOpen Z e).ι ≫ ξ) := by
  rintro ⟨w, hw⟩
  have hw' : ξ w.val = ξ z.val := hw
  have hwU : ξ w.val ∈ U := by rw [hw']; exact hz
  have he : (⟨w.val, hwU⟩ : (ξ ⁻¹ᵁ U).toScheme) = ⟨z.val, hz⟩ := by
    apply (ξ ∣_ U).isOpenEmbedding.injective
    apply Subtype.ext
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
    exact hw'
  have ew : w.val = z.val := congrArg Subtype.val he
  have hz' : _root_.ConnectedComponents.mk z.val = c := z.property
  exact h (hz'.symm.trans ((congrArg _root_.ConnectedComponents.mk ew.symm).trans w.property))

end Multidegree
open Multidegree

/-- The quotient of line classes by connected families is identified by the
normalization multidegree with the full component lattice. -/
theorem normalizationMultidegreeProof : NormalizationMultidegreeStatement.{u} := by
  intro k _ _ Y _ hproj hd Z _ ξ hξ
  have : IsProper Y.hom := hproj.isProper
  have : IsNoetherian Y.left := isNoetherian_of_locallyOfFiniteType Y.hom
  have : IsFinite ξ := hξ.1
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace ξ
  have : Finite (_root_.ConnectedComponents Z) := finite_componentIndex_of_compact
  obtain ⟨U, hU, hpre, hiso⟩ := hξ.2.2
  let C := _root_.ConnectedComponents Z
  let i (c : C) := (componentOpen Z c).ι ≫ ξ
  have hi (c : C) : IsIntegral (componentScheme Z c) := (component_geometry Y hd hξ c).1
  have hp (c : C) : IsProper (i c ≫ Y.hom) := by
    unfold i
    rw [Category.assoc]
    exact (component_geometry Y hd hξ c).2.1
  have hs (c : C) : SmoothOfRelativeDimension 1 (i c ≫ Y.hom) := by
    unfold i
    rw [Category.assoc]
    exact (component_geometry Y hd hξ c).2.2.2
  have hdim (c : C) := (component_geometry Y hd hξ c).2.2.1
  have ho (c : C) : IsOpenImmersion (i c ∣_ U) := by
    unfold i
    rw [morphismRestrict_comp]
    infer_instance
  have hne (c : C) : Nonempty (i c ⁻¹ᵁ U).toScheme := by
    have h : Dense ((i c ⁻¹ᵁ U) : Set (componentScheme Z c)) :=
      hpre.preimage (componentOpen Z c).ι.isOpenEmbedding.isOpenMap
    exact h.nonempty.to_subtype
  let a (c : C) := chartClass Y (i c) (hdim c) U (hne c)
  let d (c : C) := componentDegree Y (i c) (hdim c)
  have hb : Function.Bijective (AddMonoidHom.pi d) := by
    refine lattice d
      (fun c => lineClass Y (a c).val) (fun c => (a c).degree) ?_ ?_
    · intro c e h
      have h0 := (a e).away _ (i c) (separate_components Y (ξ := ξ) U h)
      unfold d
      rw [componentDegree_apply, h0, map_zero]
    · intro H hH l
      obtain ⟨v, rfl⟩ := lineClass_surjective Y l
      refine generated Y.hom (curve_dim_le hd) U (finite_compl hd U hU)
        (H.comap (lineClass Y)) ?_ v
      intro x hx hc
      obtain ⟨c, hr⟩ := cover_component Y (ξ := ξ) U x hx
      obtain ⟨h, he⟩ := (a c).point x hx hr hc
      refine ⟨h, ?_⟩
      change lineClass Y (idealClass h) ∈ H
      rw [he]
      exact hH c
  let D := normalizationDegreeHom Y hd hξ
  have bij : Function.Bijective D := hb
  let f := D.comp (lineClass Y)
  have surj : Function.Surjective f := bij.surjective.comp (lineClass_surjective Y)
  have he : ∀ a b, f a = f b ↔ lineClass Y a = lineClass Y b := by
    intro a b
    change D (lineClass Y a) = D (lineClass Y b) ↔ _
    exact bij.injective.eq_iff
  refine ⟨lineComponentsEquivOfSurjective Y f surj he, ?_⟩
  intro L
  rw [lineComponentsEquivOfSurjective_class]
  exact normalizationDegreeHom_classOf Y hd hξ L

end Langlands.Ngo.Hitchin
