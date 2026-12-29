import Langlands.Stabilization.Geometric.Descent.ProperFiniteness
import Langlands.Stabilization.Geometric.Descent.TorusConjugacyFibre

/-! # Proper semisimple indices from a common geometric torus at one place -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.ProperRow

open GroupScheme hiding geometricPoint
open GroupScheme.GaloisPointComparison StableComponentRatio TwistedElliptic

section Local

variable {k : Type} [Field k] [CharZero k] {C D : Component k}

/-- Fixed geometric torus embeddings for comparison of semisimple classes
in two components over the same field. -/
structure CommonTorus (C D : Component k) where
  T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure k)))
  left : T.toGrp ⟶ baseChanged k (AlgebraicClosure k) C.G
  right : T.toGrp ⟶ baseChanged k (AlgebraicClosure k) D.G
  left_max : IsMaximalTorus left
  right_max : IsMaximalTorus right

namespace CommonTorus

variable (J : CommonTorus C D) (x : D.points)

def Represents (y : C.points) : Prop :=
  ∃ t ∈ torusFibre J.right (rationalExtend k (AlgebraicClosure k) D.G x),
    IsConj (geometricPoint y) (eps C.G (rationalPoints.map J.left t))

/-- Classes on the left that correspond to one fixed point on the right. -/
def classes : Set (ConjClasses (Geom C.G)) :=
  (fun t => ConjClasses.mk (eps C.G (rationalPoints.map J.left t))) ''
    torusFibre J.right (rationalExtend k (AlgebraicClosure k) D.G x)

theorem finite_classes : (J.classes x).Finite := by
  have hd := connectedReductiveFieldExtensionStatement k (AlgebraicClosure k) D.G D.reductive
  exact (finite_torusFibre hd J.right_max.1 J.right_max.2.1 _).image _

theorem mem_classes {y z : C.points} (hy : J.Represents x y)
    (hz : StableConjugate C.reductive z y) : ConjClasses.mk (geometricPoint z) ∈ J.classes x := by
  obtain ⟨t, ht, he⟩ := hy
  exact ⟨t, ht, (ConjClasses.mk_eq_mk_iff_isConj.mpr (hz.geometric.trans he)).symm⟩

end CommonTorus
end Local

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ} {ha : A ∈ W.cases}
    (X : ∀ x : ↥(properRows A a), Model ha x)

/-- A common geometric description of the proper rows at one place.
For each datum and component the embeddings are fixed as the rows vary. -/
structure TorusComparison where
  place : ↥A.V
  target : A.G.Points A.V
  representative : target ∈ (A.D.semisimple a).val
  torus : ∀ (e : A.C.proper.reps.Index) (j : (A.C.proper.aux e).base.Index),
    let Q := (A.C.proper.aux e).base
    CommonTorus ((Q.localGroup place.val).component (Q.indices A.V j place))
      ((A.G.localGroup place.val).component (target.1 place))
  represents : ∀ x : ↥(properRows A a),
    (torus x.val.val.1.1 ((aux x).extension.index (X x).B.i)).Represents (target.2 place)
      ((X x).B.x place)

namespace TorusComparison

variable {X} (J : TorusComparison X)

theorem local_image (e : A.C.proper.reps.Index) (j : (A.C.proper.aux e).base.Index) :
    localClass (A.C.proper.aux e).base j J.place.val '' sections X e j ⊆
      (J.torus e j).classes (J.target.2 J.place) := by
  rintro _ ⟨s, ⟨t, ht⟩, rfl⟩
  let P (p : PointSpace A) :=
    localClass (A.C.proper.aux p.1).base p.2.1 J.place.val p.2.2 ∈
      (J.torus p.1 p.2.1).classes (J.target.2 J.place)
  change P ⟨e, j, s⟩
  rw [← ht]
  exact CommonTorus.mem_classes _ _ (J.represents t.1) (((X t.1).Y.rep t.2.val).matchesAt.2 J.place)

include J in
theorem finite (B : ∀ e j, BoundedCover ((A.C.proper.aux e).base.component j) (sections X e j)) :
    (Set.range (key X)).Finite := by
  apply finite_key X B
  exact fun e j => ⟨J.place.val, ((J.torus e j).finite_classes _).subset (J.local_image e j)⟩

end TorusComparison

end Langlands.Stabilization.Geometric.Descent.ProperRow
