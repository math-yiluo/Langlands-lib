import Langlands.Endoscopy.Weighted.SchemeOrbitExpansion
import Langlands.Ngo.Counting.DMComparisonProof

/-! # Twisted Frobenius on coarse classes of a geometric stack fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CoarseClasses
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme GaloisPoint
open Langlands.Ngo.Counting TwistAverage
open scoped CategoryTheory.MonObj CategoryTheory.Bicategory
universe u v b
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

section Transport
variable {B : Type v} [Category.{b} B] {C M : Type*} [Category C] (P : CoarseClasses C M)
  (e : B ≌ C)

/-- Express the coarse class map on an equivalent category of geometric objects. -/
def along : CoarseClasses B M where
  point x := P.point (e.functor.obj x)
  onto m := by
    obtain ⟨y, rfl⟩ := P.onto m
    exact ⟨e.inverse.obj y, (P.same _ _).mpr ⟨e.counitIso.app y⟩⟩
  same x y := (P.same _ _).trans ⟨fun h => h.map e.functor.preimageIso,
    fun h => h.map e.functor.mapIso⟩
  finite x := by
    let := P.finite (e.functor.obj x)
    exact Finite.of_injective e.functor.map e.functor.map_injective

/-- Objectwise compatibility suffices to identify the induced map of coarse points. -/
theorem along_obj (L : B ⥤ B) (F : C ⥤ C) (τ : M → M)
    (hF : ∀ x, P.point (F.obj x) = τ (P.point x))
    (hc : ∀ x, Nonempty (e.functor.obj (L.obj x) ≅ F.obj (e.functor.obj x))) (x : B) :
    (P.along e).point (L.obj x) = τ ((P.along e).point x) :=
  ((P.same _ _).mpr (hc x)).trans (hF _)

end Transport

open private Langlands.Ngo.Counting.class_map Langlands.Ngo.Counting.class_frobenius
  from Langlands.Ngo.Counting.DMComparisonProof

variable {k : Type u} [Field k] {D : StackDiagram k} {X : Over (Spec (.of k))}
  {π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X}
  (hD : IsDMWithQuasiCompactDiagonal k D)
  (hπ : IsCoarseSpace (A := (AlgebraicSpace.schemeToSpace _).obj X) π)

/-- Geometric points of a coarse scheme classify geometric stack objects. -/
def ofStack : CoarseClasses (geometricFiber k D) (RingPoint k X (AlgebraicClosure k)) where
  point := geometricClass k D π
  onto := (Langlands.Ngo.Counting.class_map hπ CategoryTheory.Equivalence.refl).1
  same := (Langlands.Ngo.Counting.class_map hπ CategoryTheory.Equivalence.refl).2
  finite x := geometricInertia _ D hD.1 hD.2 (AlgebraicClosure k)
    (Spec.algebraMap k (AlgebraicClosure k)) x x

variable [Finite k] {G : CommGroupScheme (Spec (.of k))} {a : SchemeAction G.toGrp X}

theorem stack_frobenius (x : geometricFiber k D) :
    (ofStack hD hπ).point ((stackFrobenius k D 1).obj x) =
      pointFrobenius k X ((ofStack hD hπ).point x) := by
  simpa only [pow_one, ofStack] using Langlands.Ngo.Counting.class_frobenius (π := π) 1 x

variable (A : GeometricStackAction k D G a π)

/-- Apply geometric Frobenius and then translate by the inverse Frobenius image. -/
def stackTwist (p : geometricPoints k G) : A.action.Fiber ⥤ A.action.Fiber :=
  A.action.onFiber _ (A.frob 1) ⋙ A.action.translate (geometricFrobeniusOnPoints k G.toGrp p)⁻¹

theorem stackTwist_point (p : geometricPoints k G) (x : A.action.Fiber) :
    ((ofStack hD hπ).along A.identify).point ((stackTwist A p).obj x) =
      geometricTwist k G a p (((ofStack hD hπ).along A.identify).point x) := by
  let := geometricAction k G a
  have he := (ofStack hD hπ).along_obj A.identify (A.action.onFiber _ (A.frob 1))
    (stackFrobenius k D 1) (pointFrobenius k X) (stack_frobenius hD hπ)
    (fun y => ⟨(A.restriction 1).app y⟩) x
  exact (A.equivariant _ _).trans (congrArg ((geometricFrobeniusOnPoints k G.toGrp p)⁻¹ • ·) he)

/-- A presentation of the geometric fibre intertwining the twists up to objectwise
isomorphism induces the geometric twist on the coarse scheme. -/
theorem stackTwist_along {B : Type v} [Category.{b} B] (e : B ≌ A.action.Fiber)
    (p : geometricPoints k G) (L : B ⥤ B)
    (hc : ∀ x, Nonempty (e.functor.obj (L.obj x) ≅ (stackTwist A p).obj (e.functor.obj x)))
    (x : B) :
    (((ofStack hD hπ).along A.identify).along e).point (L.obj x) = geometricTwist k G a p
      ((((ofStack hD hπ).along A.identify).along e).point x) :=
  ((ofStack hD hπ).along A.identify).along_obj e L _ _ (stackTwist_point hD hπ A p) hc x

end Langlands.Endoscopy.Weighted.CoarseClasses
