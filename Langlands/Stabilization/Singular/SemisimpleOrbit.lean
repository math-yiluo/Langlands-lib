import Langlands.Stabilization.Singular.SemisimpleCentralizer
import Langlands.Stabilization.Elliptic.ConjugacyRelation

/-! # The geometric orbit and the adelic conjugacy relation -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme GroupScheme.GaloisPointComparison Global Elliptic Elliptic.ConjugacyRelation
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A torus containing the geometric point, the reduced closed orbit with
smooth conjugacy relation, and compact finiteness in that geometric class. -/
def SemisimpleOrbitStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G),
    (∃ (T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
      (i : T.toGrp ⟶ baseChanged F (AlgebraicClosure F) G), IsMaximalTorus i ∧
      ∃ t : rationalPoints T.toGrp,
        baseChangeCoeffEquiv F (AlgebraicClosure F) G (rationalPoints.map i t) = r.geometricPoint) ∧
    (∃ (O : Over (Spec (CommRingCat.of F))) (i : O ⟶ G.X), IsClosedImmersion i.left ∧
      IsReduced O.left ∧
      (∀ x : Lie.AffinePoints G (AlgebraicClosure F),
        (∃ p : (algSpec (CommRingCat.of F)).obj
          (op (CommAlgCat.of F (AlgebraicClosure F))) ⟶ O, p ≫ i = x) ↔ IsConj r.geometricPoint x) ∧
      Smooth (pullback.fst (inclusion i) (pairs G)).left ∧
      Surjective (pullback.fst (inclusion i) (pairs G)).left ∧
      GeometricallyConnected (pullback.fst (inclusion i) (pairs G)).left) ∧
    (∃ D : Set (AdelicGroupPoints F G), IsClosed D ∧ adelicLocus F G r.geometricClass ⊆ D ∧
      IsLocallyConstant (fun y : D => ConjClasses.mk y.val)) ∧
    (∀ y : AdelicGroupPoints F G, r.InClass y → IsClosed {x | IsConj y x}) ∧
    ∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      {a : AdelicClasses F G r.geometricClass | ∃ x ∈ C, ConjClasses.mk x = a.val}.Finite

end Langlands.Stabilization.Singular
