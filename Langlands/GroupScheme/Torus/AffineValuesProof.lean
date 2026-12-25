import Langlands.GroupScheme.Torus.AffineValues

/-! # Descent from the image of an affine coordinate map -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.AffineCoordinates

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] (G : GroupScheme (Spec (CommRingCat.of R)))
  [IsAffine G.X.left] {A C : Type u} [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]

private theorem spec_range {A B D : CommRingCat.{u}} (f : A ⟶ B) (e : Spec A ≅ Spec D) :
    Set.range f.hom = Set.range (Spec.preimage (Spec.map f ≫ e.hom)).hom := by
  have eq {U V : CommRingCat.{u}} (x : Spec B ⟶ Spec U) (y : Spec U ⟶ Spec V) :
      Spec.preimage (x ≫ y) = Spec.preimage y ≫ Spec.preimage x := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_preimage]
  have rev : Spec.preimage ((Spec.map f ≫ e.hom) ≫ e.inv) = f := by simp
  rw [eq] at rev
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨(Spec.preimage e.inv).hom z, congrArg (fun h => CommRingCat.Hom.hom h z) rev⟩
  · rw [eq, Spec.preimage_map]
    rintro _ ⟨z, rfl⟩
    exact ⟨(Spec.preimage e.hom).hom z, rfl⟩

private theorem global_values (x : Lie.AffinePoints G A) :
    values G x = Set.range (Spec.preimage (x.left ≫ G.X.left.toSpecΓ)).hom := by
  obtain ⟨p, rfl⟩ := (pointEquiv G (CommAlgCat.of R A)).surjective x
  rw [values, Equiv.symm_apply_apply]
  let e := (Over.forget _).mapIso (coordinateSchemeIso G) ≪≫ G.X.left.isoSpec
  change Set.range p.hom = Set.range (Spec.preimage
    ((Spec.map (CommRingCat.ofHom p.hom.toRingHom) ≫ (coordinateSchemeIso G).hom.left) ≫
      G.X.left.toSpecΓ)).hom
  rw [Category.assoc]
  exact spec_range (CommRingCat.ofHom p.hom.toRingHom) e

private theorem values_map (f : A →ₐ[R] C) (x : Lie.AffinePoints G A) :
    values G (Lie.affineMap G f x) = f '' values G x := by
  obtain ⟨p, rfl⟩ := (pointEquiv G (CommAlgCat.of R A)).surjective x
  rw [Lie.affineMap_apply, ← pointEquiv_comp, values, values, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact Set.range_comp f p.hom

private theorem values_lift (f : C →ₐ[R] A) (hf : Function.Injective f) (x : Lie.AffinePoints G A) :
    x ∈ Set.range (Lie.affineMap G f) ↔ values G x ⊆ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [values_map]
    exact Set.image_subset_range _ _
  · obtain ⟨p, rfl⟩ := (pointEquiv G (CommAlgCat.of R A)).surjective x
    rw [values, Equiv.symm_apply_apply]
    intro h
    let d := p.hom.codRestrict f.range (fun z => h ⟨z, rfl⟩)
    let g := (AlgEquiv.ofInjective f hf).symm.toAlgHom.comp d
    refine ⟨pointEquiv G (CommAlgCat.of R C) (CommAlgCat.ofHom g), ?_⟩
    rw [Lie.affineMap_apply, ← pointEquiv_comp]
    congr 1
    ext z
    exact congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply (d z))

private theorem values_base (x : Lie.AffinePoints G A) (S : Type u)
    [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]
    [IsAffine ((GroupScheme.baseChange (algebraBaseMap R S)).obj G).X.left]
    (B : Subalgebra S A) :
    let H := (GroupScheme.baseChange (algebraBaseMap R S)).obj G
    values H ((Lie.affineBaseChangeEquiv R S G A).symm x) ⊆ (B : Set A) ↔
      values G x ⊆ (B : Set A) := by
  intro H
  let : Algebra R B := (B.restrictScalars R).algebra
  have hB : (B : Set A) = Set.range B.val := by
    exact congrArg SetLike.coe B.range_val.symm
  rw [hB, ← values_lift H B.val Subtype.val_injective]
  change _ ↔ values G x ⊆ Set.range (B.val.restrictScalars R)
  rw [← values_lift G _ Subtype.val_injective]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Lie.affineBaseChangeEquiv R S G B y, ?_⟩
    rw [← Lie.affineBaseChangeEquiv_naturality, hy, MulEquiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    refine ⟨(Lie.affineBaseChangeEquiv R S G B).symm y, ?_⟩
    apply (Lie.affineBaseChangeEquiv R S G A).injective
    rw [Lie.affineBaseChangeEquiv_naturality, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Affine evaluation commutes with coefficient maps, detects lifts, and tests
subalgebra containment before or after scalar extension. -/
theorem affineValues : AffineValuesStatement.{u} := by
  intro R _ G _ A _ _ x
  exact ⟨global_values G x, fun _ _ _ f => values_map G f x,
    fun _ _ _ f hf => values_lift G f hf x, fun S _ _ _ _ _ B => values_base G x S B⟩

end Langlands.GroupScheme.AffineCoordinates
