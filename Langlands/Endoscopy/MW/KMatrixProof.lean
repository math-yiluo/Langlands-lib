import Langlands.Endoscopy.MW.KMatrix
import Langlands.Endoscopy.MW.KDualProof
import Langlands.Endoscopy.MW.MatrixCentreProof

/-! # Transporting matrix charts between pinned real components -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality Parameter Weil.Archimedean

attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KSpace.DualLift

section
variable {S : Scheme.{0}} {G H : GroupScheme S} (e : G ≅ H)

private def back : (𝟙_ (Over S) ⟶ H.X) ≃* (𝟙_ (Over S) ⟶ G.X) where
  toFun x := x ≫ e.inv.hom.hom
  invFun y := y ≫ e.hom.hom.hom
  left_inv x := (Category.assoc _ _ _).trans
    ((congrArg (fun m : H ⟶ H => x ≫ m.hom.hom) e.inv_hom_id).trans (Category.comp_id _))
  right_inv x := (Category.assoc _ _ _).trans
    ((congrArg (fun m : G ⟶ G => x ≫ m.hom.hom) e.hom_inv_id).trans (Category.comp_id _))
  map_mul' _ _ := MonObj.mul_comp _ _ _

private theorem back_intertwine {a : Aut G} {b : Aut H}
    (h : a.asIso ≪≫ e = e ≪≫ b.asIso) (x : 𝟙_ (Over S) ⟶ H.X) :
    onSections G a (back e x) = back e (onSections H b x) := by
  have hh : a.asIso.hom ≫ e.hom = e.hom ≫ b.asIso.hom := congrArg Iso.hom h
  have he : e.inv ≫ a.asIso.hom = b.asIso.hom ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hh, Category.assoc, e.hom_inv_id, Category.comp_id]
  change (x ≫ e.inv.hom.hom) ≫ a.asIso.hom.hom.hom = (x ≫ b.asIso.hom.hom.hom) ≫ e.inv.hom.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun m : H ⟶ G => x ≫ m.hom.hom) he

end

variable {K : KSpace} {i j : K.family.Index}
  {p : ComponentPin (K.family.component i)} {q : ComponentPin (K.family.component j)}
  (f : K.DualLift i j p q) (C : MatrixChart p realWeilProjection (K.θ i))

private theorem back_weil (w : RealWeil) (x : DualPoints q) :
    dualWeilAction p realWeilProjection.toMonoidHom w (back f.pin.groupIso x) =
      back f.pin.groupIso (dualWeilAction q realWeilProjection.toMonoidHom w x) := by
  have hs := kPinned_spec.2 K j i q p
  exact back_intertwine f.pin.groupIso (f.compares.intertwine
    (pinningStar p (realWeilProjection w)) (pinningStar q (realWeilProjection w))
    (hs.2.2.2.2.2.2.1 _)) x

private theorem back_twist (x : DualPoints q) :
    dualPointTwist p (K.θ i) (back f.pin.groupIso x) =
      back f.pin.groupIso (dualPointTwist q (K.θ j) x) :=
  back_intertwine _ f.twist x

private theorem restrict_apply (x : DualPoints q) :
    (C.R.restrict f.pin.groupIso.inv).rationalMatrix x =
      C.R.rationalMatrix (back f.pin.groupIso x) :=
  C.R.rationalMatrix_restrict _ _

private theorem restrict_range :
    (C.R.restrict f.pin.groupIso.inv).rationalMatrix.range = C.R.rationalMatrix.range := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (f.restrict_apply C x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (back f.pin.groupIso).surjective y
    exact ⟨x, f.restrict_apply C x⟩

/-- Keep the matrix group and splitting and reparametrize its dual by the
inverse pinned comparison. -/
def transportChart : MatrixChart q realWeilProjection (K.θ j) where
  L := C.L
  R := C.R.restrict f.pin.groupIso.inv
  closed := by
    have : IsClosedImmersion C.R.hom.hom.left := C.closed
    change IsClosedImmersion (f.pin.groupIso.inv.hom.hom.left ≫ C.R.hom.hom.left)
    have : IsIso f.pin.groupIso.inv.hom.hom.left :=
      ⟨f.pin.groupIso.hom.hom.hom.left,
        congrArg (fun m : DualGroup q ⟶ DualGroup q => m.hom.hom.left) f.pin.groupIso.inv_hom_id,
        congrArg (fun m : DualGroup p ⟶ DualGroup p => m.hom.hom.left) f.pin.groupIso.hom_inv_id⟩
    have : IsClosedImmersion f.pin.groupIso.inv.hom.hom.left := inferInstance
    infer_instance
  faithful := by
    intro x y h
    rw [f.restrict_apply, f.restrict_apply] at h
    exact (back f.pin.groupIso).injective (C.faithful h)
  σ := C.σ
  continuous := C.continuous
  mem g w := by rw [f.restrict_range, C.mem]
  weil w x := by rw [f.restrict_apply, f.restrict_apply, C.weil, f.back_weil]
  twist x := by rw [f.restrict_apply, f.restrict_apply, C.twist, f.back_twist]
  commute := C.commute
  finite := C.finite

theorem realModel_eq (a : WeilCocycles p realWeilProjection) :
    (f.transportChart C).realModel (K.compareCocycles i j p q a) = C.realModel a := by
  apply congrArg (fun b => RealMatrixModel.mk C.L C.σ b)
  funext w
  have hz : (back f.pin.groupIso).symm (centralPoint p (a.val w)) =
      centralPoint q ((K.compareCocycles i j p q a).val w) := f.compares.onTorus _
  change (C.R.restrict f.pin.groupIso.inv).rationalMatrix
    (centralPoint q ((K.compareCocycles i j p q a).val w)) = C.R.rationalMatrix (centralPoint p (a.val w))
  rw [f.restrict_apply, ← hz, MulEquiv.apply_symm_apply]

end KSpace.DualLift

theorem KTriplet.common (A : KTriplet)
    (C : MatrixChart A.p realWeilProjection (A.space.θ A.i))
    (a : WeilCocycles A.p realWeilProjection) (ha : A.T.Represents a) : A.CommonCoordinates C a := by
  refine ⟨(C.matrixCocycle_iff _).mpr ?_, ?_⟩
  · refine ⟨a, rfl, ?_⟩
    intro b hb
    apply Subtype.ext
    funext w
    apply Subtype.ext
    apply C.torusMatrix_injective
    exact congrFun hb w
  · intro E hE j q
    obtain ⟨f⟩ := KSpace.DualLift.exists_lift A.space A.i j A.p q
    refine ⟨f, f.transportChart C, A.space.compareCocycles A.i j A.p q a, HEq.rfl, ?_,
      fun _ _ => rfl, f.realModel_eq C a⟩
    change centralClass _ _ a = A.T.a at ha
    rw [A.space.classTransport_unique hE, ← ha]
    rfl

theorem kMatrix : KMatrixStatement := by
  intro A
  refine ⟨?_, A.common⟩
  have h := matrixTriplet A.p realWeilProjection A.T
  rw [A.twist] at h
  obtain ⟨C, hc, halg, _⟩ := h
  obtain ⟨a, ha⟩ := (centralClass_spec _ _).1 A.T.a
  exact ⟨C, a, ha, hc, halg, A.common C a ha⟩

end Langlands.Endoscopy.MW
