import Langlands.Ngo.Local.AffineSpringerAction
import Langlands.AlgebraicGeometry.IndSchemePresentation.Reduction
import Langlands.GroupScheme.SchemeActionQuotientSheaf
import Langlands.GroupScheme.AffinePoints

/-! # Lattice quotients of the reduced affine Springer fibre -/

universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local.SpringerComparison

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
  (c : SpringerComparison p b χ ε) (a : DiscParameter K p)
  {Λ : Type u} [CommGroup Λ] (l : Λ →* (c.picard a).obj (CommAlgCat.of K K))

/-- A section of the quotient of the Picard component group by torsion.
Two points have equal images just when some common positive power puts
them in the same connected component. -/
def IsComponentLift (P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat)) : Prop :=
  letI : TopologicalSpace ((c.picard a).obj (CommAlgCat.of K K)) := P.geometricTopology
  ∃ q : (c.picard a).obj (CommAlgCat.of K K) →* Λ, Function.LeftInverse q l ∧
    ∀ x y, q x = q y ↔ ∃ n : ℕ, 0 < n ∧ y ^ n ∈ connectedComponent (x ^ n)

/-- A single bounded truncation suffices up to lattice translation. -/
def HasSpringerTruncation (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor) : Prop :=
  let A := CommAlgCat.of K K
  ∃ d, ∀ x : (affineSpringer p b ε a).toFunctor.obj A,
    ∃ i, ∃ z ∈ M.stageRange d, ((c.action a).action A).smul (l i) z = x

set_option maxHeartbeats 1800000 in
/-- A discrete group scheme acting on the reduction and inducing the
prescribed Picard translations on all affine tests. -/
structure ReducedLatticeAction {M : IndSchemePresentation (affineSpringer p b ε a).toFunctor}
    (R : M.Reduction) where
  D : GroupScheme (Spec (CommRingCat.of K))
  etale : Etale D.X.hom
  points : Λ ≃* D.affinePoints (CommAlgCat.of K K)
  action : SchemeAction D R.X
  compatibility (A : CommAlgCat.{u} (CommRingCat.of K)) (i : Λ)
      (x : (algSpec _).obj (op A) ⟶ R.X) :
    let f : CommAlgCat.of K K ⟶ A := CommAlgCat.ofHom (Algebra.ofId K A)
    R.points A (action.act (D.affinePointMap f (points i)) x) =
      ((c.action a).action A).smul ((c.picard a).map f (l i)) (R.points A x)

/-- Projective representability of the fppf quotient of the actual reduction
with its lattice action. -/
def HasProjectiveLatticeQuotient {M : IndSchemePresentation (affineSpringer p b ε a).toFunctor}
    (R : M.Reduction) : Prop :=
  ∃ (B : c.ReducedLatticeAction a l R) (Y : Over (Spec (CommRingCat.of K))) (π : R.X ⟶ Y),
    IsProjectiveMorphism Y.hom ∧ IsFppfActionQuotient B.action ((schemeSheaf _).map π)

end Langlands.Ngo.Local.SpringerComparison
