import Langlands.Stabilization.Elliptic.AdelicFibre

/-! # The localization fibre of a rational conjugacy class -/

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Elliptic

private theorem isConjOnCover_iff_class_eq (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (x y : SectionPoints F G) :
    IsConjOnCover (Over.mk (algebraBaseMap F (AlgebraicClosure F))) x y ↔
      ConjClasses.mk (extendSection F G (AlgebraicClosure F) y) =
        ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  unfold IsConjOnCover
  refine exists_congr fun g => ?_
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul]
  exact Iff.rfl

/-- The rational classes in the localization fibre at `x` correspond to the relative
Hasse kernel of its centralizer inclusion, giving the bijection behind Kottwitz (9.6.2). -/
theorem adelicFibre (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (z : GeometricClass F G) (x : SectionPoints F G)
    (hx : ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) = z)
    (I : GroupScheme (Spec (CommRingCat.of F))) (i : I ⟶ G)
    (hi : (G.pointCentralizer x).IsRepresentedBy i)
    [Smooth I.X.hom] [GeometricallyConnected I.X.hom] :
    AdelicFibreStatement F G z x hx I i hi := by
  refine ⟨Equiv.trans ?_ (adelicallyConjugateClassesEquivRelativeHasseKernel hi)⟩
  let p (c : ConjClasses (SectionPoints F G)) :=
    ConjClasses.map (extendSection F G (AlgebraicClosure F)) c = z
  let q (c : ConjClasses (SectionPoints F G)) :=
    ConjClasses.map (extendSection F G (Adeles F)) c =
      ConjClasses.mk (extendSection F G (Adeles F) x)
  -- Forget the proof of geometric class when comparing the two adelic classes.
  refine Equiv.trans (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff) ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter p q).trans ?_
  -- Restrict rational conjugacy to the representatives satisfying both conditions.
  unfold AdelicallyConjugateClasses
  refine Equiv.subtypeQuotientEquivQuotientSubtype (s₁ := IsConj.setoid (SectionPoints F G))
    _ (fun c => p c ∧ q c) (fun y => ?_) (fun _ _ => Iff.rfl)
  refine and_congr ?_ ?_
  · rw [isConjOnCover_iff_class_eq F G x y, hx]
    rfl
  · change IsConj (extendSection F G (Adeles F) x) (extendSection F G (Adeles F) y) ↔
      ConjClasses.mk (extendSection F G (Adeles F) y) =
        ConjClasses.mk (extendSection F G (Adeles F) x)
    rw [eq_comm, ConjClasses.mk_eq_mk_iff_isConj]

end Langlands.Stabilization.Elliptic
