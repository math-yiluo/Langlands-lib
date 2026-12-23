import Langlands.Ngo.Local.SpringerQuotientSpace
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionRepresentability

/-! # Proper scheme representation of the Springer quotient -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- The lattice quotient of the reduced affine Springer fibre is a reduced
proper scheme in which any finite set lies in an affine open. It admits
a finite surjection from a reduced projective scheme. -/
def SpringerSchemeQuotientStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let A := CommAlgCat.of K K
    let S := Spec (CommRingCat.of K)
    let F := (affineSpringer p b ε a).toFunctor
    let H := c.picard a ⋙ forget CommGrpCat
    ∀ (P : IndSchemePresentation H) (M : IndSchemePresentation F), P.FiniteType →
      M.Projective → ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
      (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
      ∀ (R : M.Reduction) (B : c.ReducedLatticeAction a l R),
        ∃ (Y : Over S) (ρ : R.X ⟶ Y), IsReduced Y.left ∧ IsProper Y.hom ∧
          Langlands.AlgebraicGeometry.PointTopology.HasFiniteAffineNeighborhoods Y.left ∧
          IsFppfActionQuotient B.action ((schemeSheaf S).map ρ) ∧
          Etale ρ.left ∧ Surjective ρ.left ∧
          ∃ (Z : Over S) (f : Z ⟶ Y), IsReduced Z.left ∧ IsProjectiveMorphism Z.hom ∧
            _root_.AlgebraicGeometry.IsFinite f.left ∧ Surjective f.left

end Langlands.Ngo.Local
