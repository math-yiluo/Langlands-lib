import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.ChevalleyIntegral.NeutralRepresentation
import Langlands.GroupScheme.MatrixRepresentation.Pullback
import Langlands.GroupScheme.Reductive.BaseChange

/-! # Change of base and field coordinates of a neutral realization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.GroupScheme

namespace Lie

variable {R : CommRingCat.{u}} {G H : GroupScheme (Spec R)}
  (e : G ≅ H) (A : Type u) [CommRing A] [Algebra R A]

/-- Transport of affine points under an isomorphism of groups. -/
def postIso : AffinePoints G A ≃* AffinePoints H A where
  toFun x := x ≫ e.hom.hom.hom
  invFun x := x ≫ e.inv.hom.hom
  left_inv x := by
    change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id]
    exact Category.comp_id _
  right_inv x := by
    change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id]
    exact Category.comp_id _
  map_mul' x y := MonObj.mul_comp _ _ _

end Lie

namespace ChevalleyIntegral.NeutralRepresentation

open SplitExistence

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum J X Y} {b : P.Base} {D : ChevalleyData P b}
  {R : Type u} [CommRing R] (M : NeutralRepresentation D R)

abbrev rep : MatrixRepresentation M.N (Fin D.n) := M.i

theorem immersion : IsImmersion M.rep.hom.hom.left := by
  obtain ⟨T, j, l, -, hj, hl, h⟩ := M.factor
  have : IsClosedImmersion l.hom.hom.left := hl
  unfold rep
  rw [← h]
  change IsImmersion (j.hom.hom.left ≫ l.hom.hom.left)
  infer_instance

variable (S : Type u) [CommRing S] [Algebra R S]

private theorem newFibre (k : Type u) [Field k] [Algebra S k] (H : D.ChevGroup k) :
    ∃ e : H.H ≅ (baseChange (Spec.algebraMap S k)).obj
        ((baseChange (Spec.algebraMap R S)).obj M.N),
      e.hom ≫ (M.rep.pullAlong (Spec.algebraMap R S)).pullAlong (Spec.algebraMap S k) = H.i := by
  let : Algebra R k := ((algebraMap S k).comp (algebraMap R S)).toAlgebra
  have h : Spec.algebraMap S k ≫ Spec.algebraMap R S = Spec.algebraMap R k := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  let a := Descent.pullbackComparison _ _ _ h M.N
  refine ⟨M.fieldIso k H ≪≫ a.symm, ?_⟩
  rw [M.rep.pullAlong_comp _ _ _ h, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change (M.fieldIso k H).hom ≫ a.inv ≫ a.hom ≫ M.rep.pullAlong _ = _
  rw [Iso.inv_hom_id_assoc]
  exact M.comp k H

/-- Pullback of a neutral representation to an arbitrary algebra, keeping the
field identifications and the open-then-closed factorization. -/
def extend : NeutralRepresentation D S := by
  let f := Spec.algebraMap R S
  refine ⟨(baseChange f).obj M.N, M.red.baseChange f, M.rep.pullAlong f, ?_,
    fun k _ _ H => Classical.choose (M.newFibre S k H),
    fun k _ _ H => Classical.choose_spec (M.newFibre S k H)⟩
  obtain ⟨T, j, l, ht, hj, hl, h⟩ := M.factor
  refine ⟨(baseChange f).obj T, (baseChange f).map j,
    (baseChange f).map l ≫ (GeneralLinear.baseChangeIso (Fin D.n) f).hom,
    ?_, ?_, (hl.baseChange f).comp_iso _, ?_⟩
  · exact inferInstanceAs (IsAffineHom (Limits.pullback.snd T.X.hom f))
  · exact MorphismProperty.overPullbackMap (P := @IsOpenImmersion) f _ hj
  · rw [← Category.assoc, ← Functor.map_comp, h]
    rfl

variable (k : Type u) [Field k] [Algebra R k] (H : D.ChevGroup k)

local instance : IsAffineHom M.N.X.hom := M.red.isAffineHom
local instance : IsAffineHom H.H.X.hom := H.affine
local instance : IsAffineHom ((baseChange (Spec.algebraMap R k)).obj M.N).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd M.N.X.hom (Spec.algebraMap R k)))

/-- The field points as coefficient points on the integral realization. -/
def points : Lie.AffinePoints H.H k ≃* Lie.AffinePoints M.N k :=
  (Lie.postIso (M.fieldIso k H) k).trans (Lie.affineBaseChangeEquiv R k M.N k)

/-- The field tangents as coefficient tangents on the integral realization. -/
def tangents : Additive (lieKernel H.H k) ≃ₗ[k] Additive (lieKernel M.N k) :=
  (Lie.targetEquiv (M.fieldIso k H) k).trans (Lie.kernelBaseChangeLinearEquiv R k M.N k)

theorem points_matrix (x : Lie.AffinePoints H.H k) :
    M.rep.affineMatrix (CommAlgCat.of R k) (M.points k H x) =
      GeneralLinear.affinePointsEquiv (Fin D.n) (CommRingCat.of k) (CommAlgCat.of k k)
        (x ≫ H.i.hom.hom) := by
  rw [points, MulEquiv.trans_apply, ← M.rep.affineMatrix_pullAlong]
  change GeneralLinear.affinePointsEquiv _ _ _
    ((x ≫ (M.fieldIso k H).hom.hom.hom) ≫ (M.rep.pullAlong _).hom.hom) = _
  have h : (M.fieldIso k H).hom ≫ M.rep.pullAlong (Spec.algebraMap R k) = H.i := M.comp k H
  rw [Category.assoc, ← Grp.comp_hom_hom, h]

theorem tangents_matrix (x : Additive (lieKernel H.H k)) :
    M.rep.kernelDifferential k (M.tangents k H x) = H.lieMat k x := by
  rw [tangents, LinearEquiv.trans_apply, ← M.rep.kernelDifferential_pullAlong]
  have h : (M.fieldIso k H).hom ≫ M.rep.pullAlong (Spec.algebraMap R k) = H.i := M.comp k H
  change GeneralLinear.DualNumber.coefficients (GeneralLinear.affinePointsEquiv _ _ _
    ((x.toMul.val ≫ (M.fieldIso k H).hom.hom.hom) ≫ (M.rep.pullAlong _).hom.hom)) = _
  rw [Category.assoc, ← Grp.comp_hom_hom, h]
  rfl

end ChevalleyIntegral.NeutralRepresentation
end Langlands.GroupScheme
