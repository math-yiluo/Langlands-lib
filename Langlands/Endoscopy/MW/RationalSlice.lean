import Langlands.Endoscopy.MW.RationalDiagram
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Common conjugators for a limiting pair and a regular pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
universe u
attribute [local instance] SplitPinning.towerAffine

/-- A semisimple limit of rational regular matches admits a realization with
exactly the same conjugators as some rational regular match. -/
def RationalSliceStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffine H.X.left]
    {α : G ≅ G} {β : H ≅ H}, IsConnectedReductive G → IsConnectedReductive H →
    FiniteGeometricOuterOrder α → FiniteGeometricOuterOrder β →
    ∀ (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α)
        ((baseChange (toAlgebraicClosure F)).mapIso β)), N.WeylCompatibility →
    ∀ (b : rationalPoints H) (p : rationalPoints G),
    TwistedSemisimple β b → TwistedSemisimple α p →
    let : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
    let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let up := rationalExtend F (AlgebraicClosure F) G
    let upH := rationalExtend F (AlgebraicClosure F) H
    let A := rationalTwist ((baseChange (toAlgebraicClosure F)).mapIso α)
    let B := rationalTwist ((baseChange (toAlgebraicClosure F)).mapIso β)
    (b, p) ∈ closure {z : rationalPoints H × rationalPoints G |
      Nonempty (RegularModel α z.2) ∧ N.Related (upH z.1) (up z.2)} →
    ∃ (c : rationalPoints H) (q : rationalPoints G), Nonempty (RegularModel α q) ∧
      ∃ x y t u, A.conj x (N.sourceT t * N.e) = up q ∧
        B.conj y (N.targetT (N.ξPoints t) * N.e') = upH c ∧
        A.conj x (N.sourceT u * N.e) = up p ∧
        B.conj y (N.targetT (N.ξPoints u) * N.e') = upH b

end Langlands.Endoscopy.MW
