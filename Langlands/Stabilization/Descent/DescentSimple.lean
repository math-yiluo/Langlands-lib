import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Torus.KernelDiagonalizable

/-! # Simultaneous normalization at the simple roots -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent
open GroupScheme

universe u
namespace DescentSimple

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] (P : SplitPinning H)

/-- Conjugation by a point of the torus of the pinning. -/
def act (t : rationalPoints P.torus.toGrp) (y : rationalPoints H) : rationalPoints H :=
  rationalPoints.map P.inclusion t * y * (rationalPoints.map P.inclusion t)⁻¹

/-- The marked points have disjoint torus orbits with stabilizers the
kernels of their respective simple roots. -/
def Marks (x : P.base.support → rationalPoints H) : Prop :=
  ∀ i j t, act P t (x i) = x j ↔ i = j ∧
    characterLattice.pointCharacters P.torus (Over.mk (𝟙 _)) t
      (.ofAdd (P.rootDatum.root i)) = 1

end DescentSimple

open DescentSimple

/-- Normalize arbitrary translates simultaneously. A toral permutation of
the marked points fixes the labels and acts trivially on the group. -/
def DescentSimpleStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] (P : SplitPinning H) (x : P.base.support → rationalPoints H),
    Marks P x →
    (∀ y : P.base.support → rationalPoints H, (∀ i, ∃ t, act P t (x i) = y i) →
      ∃ t, ∀ i, act P t (y i) = x i) ∧
    ∀ (t : rationalPoints P.torus.toGrp) (w : Equiv.Perm P.base.support),
      (∀ i, act P t (x i) = x (w i)) → w = 1 ∧
      rationalPoints.map P.inclusion t ∈ Subgroup.center (rationalPoints H)

end Langlands.Stabilization.Descent
