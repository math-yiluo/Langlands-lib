import Langlands.Ngo.Hitchin.NeutralReduction
import Langlands.Ngo.Hitchin.PicardKernel
import WeilConjectures.Topology.KrullDimension.Open
import Mathlib.AlgebraicGeometry.Artinian

/-! # From the Picard kernel to components -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

/-- The finite kernel assertion for the neutral inclusion in Lemma 4.10.2,
with the finite étale structure suggested by the component groups. -/
def NeutralKernelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left] [NoetherianSpace X.left]
    (J K : CommGroupScheme X.left) [IsAffineHom K.X.hom] [Smooth K.X.hom]
    (i : J ⟶ K), NeutralInclusion i →
      ∃ E : PicardKernelRepresentation X i, IsFinite E.group.X.hom ∧ Etale E.group.X.hom

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {J K : CommGroupScheme X.left} {i : J ⟶ K}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

namespace PicardKernelRepresentation

variable (E : PicardKernelRepresentation X i)

/-- The torsor underlying a reduction of the trivial bundle. -/
abbrev underlying {T : Over (Spec (.of k))} (R : picardKernelFiber X i T) :
    Bun X J.toGrp T :=
  letI := kernelAction X i
  letI := TwistBaseChange.action (family X T).hom J.toGrp K.X
  R.P

private def pointClass (x : pt ⟶ E.group.X) : picardComponents X J :=
  picardClass X J ((picardFiber X J (𝟙 pt)).obj (underlying (E.point_surjective pt x).choose))

private theorem pointClass_eq (R : picardKernelFiber X i pt) :
    E.pointClass (E.point R) = picardClass X J ((picardFiber X J (𝟙 pt)).obj (underlying R)) := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X pt).hom J.toGrp K.X
  obtain ⟨e⟩ := (E.point_eq_iff _ R).mp (E.point_surjective pt (E.point R)).choose_spec
  exact picardClass_hom X J ((picardFiber X J (𝟙 pt)).map e.hom.e)

variable [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

/-- Forget the trivialization and take the class of the underlying torsor. -/
def boundary : Additive (pt ⟶ E.group.X) →+ picardComponents X J :=
  AddMonoidHom.mk' (fun x => E.pointClass x.toMul) (by
    let _ := kernelAction X i
    let _ := TwistBaseChange.action (family X pt).hom J.toGrp K.X
    intro x y
    change E.pointClass (x.toMul * y.toMul) = E.pointClass x.toMul + E.pointClass y.toMul
    obtain ⟨R, hR⟩ := E.point_surjective pt x.toMul
    obtain ⟨S, hS⟩ := E.point_surjective pt y.toMul
    obtain ⟨Q, ⟨D, a, _⟩, hQ⟩ := E.product pt R S
    change E.point Q = E.point R * E.point S at hQ
    rw [← hR, ← hS, ← hQ, pointClass_eq, pointClass_eq, pointClass_eq,
      ← picardClass_hom X J ((picardFiber X J (𝟙 pt)).map a)]
    exact picardClass_product X J (picardFiberProduct X J (𝟙 pt) D))

theorem boundary_point (R : picardKernelFiber X i pt) :
    E.boundary (Additive.ofMul (E.point R)) =
      picardClass X J ((picardFiber X J (𝟙 pt)).obj (underlying R)) :=
  E.pointClass_eq R

variable [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom]

omit [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom] in
open TwistBaseChange in
private lemma pulledAction {Y : Scheme.{u}} (b : Y ⟶ X.left) {W : Over Y}
    (g : W ⟶ ((baseChange b).obj J.toGrp).X)
    (y : W ⟶ (Over.pullback b).obj K.X) :
    letI := kernelAction X i
    letI := TwistBaseChange.action b J.toGrp K.X
    letI := ModObj.regular K.X
    letI := TwistBaseChange.action b K.toGrp K.X
    g • y = (g ≫ ((baseChange b).map (CommGroupScheme.groupHom i)).hom.hom) • y := by
  let _ := kernelAction X i
  let _ := ModObj.regular K.X
  apply (TwistBaseChange.point b K.X W).injective
  refine (point_smul b J.toGrp K.X g y).trans ?_
  refine (kernelAction_apply X i _ _).trans ?_
  refine Eq.trans ?_ (point_smul b K.toGrp K.X
    (g ≫ (Over.pullback b).map (CommGroupScheme.groupHom i).hom.hom) y).symm
  exact congrArg (fun z => z * TwistBaseChange.point b K.X W y)
    (point_map b (CommGroupScheme.groupHom i).hom.hom g).symm

private def alongTrivial {T : Over (Spec (.of k))} (R : picardKernelFiber X i T) :
    Along ((baseChange (family X T).hom).map (CommGroupScheme.groupHom i))
      (underlying R) ((trivial K.toGrp).pullback (family X T).hom) := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  refine ⟨R.a.hom, ?_⟩
  intro W g r
  exact (R.a.equivariant g r).trans (pulledAction (i := i) (family X T).hom g (r ≫ R.a.hom))

private def ofAlongTrivial {P : FppfTorsor J.toGrp}
    (a : Along (CommGroupScheme.groupHom i) P (trivial K.toGrp)) :
    picardKernelFiber X i pt := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X pt).hom J.toGrp K.X
  let f : P.EquivariantMap K.X := ⟨a.hom, by
    intro W g p
    rw [kernelAction_apply X i]
    exact a.equivariant g p⟩
  exact ⟨P.pullback (family X pt).hom, f.pullback (family X pt).hom⟩

theorem range_boundary :
    Set.range E.boundary = reductionClasses X i (trivial K.toGrp) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨R, hR⟩ := E.point_surjective pt z.toMul
    change E.boundary (Additive.ofMul z.toMul) ∈ _
    rw [← hR, E.boundary_point]
    let a := picardFiberAlong X i (𝟙 pt) (alongTrivial R)
    let f := constantPicardFiber X K (𝟙 pt) (trivial K.toGrp)
    refine ⟨_, ⟨⟨a.hom ≫ f.iso.hom, ?_⟩⟩, rfl⟩
    intro W g r
    rw [← Category.assoc, a.equivariant, f.equivariant, Category.assoc]
  · rintro ⟨P, ⟨a⟩, rfl⟩
    refine ⟨Additive.ofMul (E.point (ofAlongTrivial a)), ?_⟩
    rw [E.boundary_point]
    exact picardClass_hom X J (constantPicardFiber X J (𝟙 pt) P)

end PicardKernelRepresentation

namespace NeutralInclusion

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left]
  [NoetherianSpace X.left] [IsAffineHom K.X.hom] [Smooth K.X.hom]
  (h : NeutralInclusion i)

theorem exact_boundary (hr : NeutralReductionStatement.{u}) (E : PicardKernelRepresentation X i) :
    letI := h.affine
    letI := h.smooth
    (h.componentMap X).ker = E.boundary.range := by
  have := h.affine
  have := h.smooth
  apply SetLike.coe_injective
  change (h.componentMap X) ⁻¹' {picardClass X K (trivial K.toGrp)} = Set.range E.boundary
  rw [h.fiber_eq hr, E.range_boundary]

include h in
theorem hasGlobalDefect_zero (hk : NeutralKernelStatement.{u}) : HasGlobalDefect X i 0 := by
  obtain ⟨E, hf, _⟩ := hk k X J K i h
  have : IsLocallyArtinian E.group.X.left := IsLocallyArtinian.of_locallyQuasiFinite E.group.X.hom
  have : Nonempty E.group.X.left :=
    ⟨(1 : pt ⟶ E.group.X).left (IsLocalRing.closedPoint k)⟩
  refine ⟨E, ?_⟩
  rw [Nat.cast_zero]
  exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) topologicalKrullDim_nonneg

end NeutralInclusion
end Langlands.Ngo.Hitchin
