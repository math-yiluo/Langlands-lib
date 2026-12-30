import Langlands.Endoscopy.MW.PointNorm

/-! # Strongly regular rational targets of an endoscopic norm -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre TwistedTransferFactor SpaceNorm
universe u
attribute [local instance] SplitPinning.towerAffine

/-- Relative strong regularity on the rational points of the contracted product. -/
def SpaceNorm.StrongTarget {F : Type u} [Field F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) θ)
    (S : EndoscopicSpace N.P α H) (δ : S.Fixed) : Prop :=
  ∃ a ∈ image N S δ.val,
    Nonempty (RegularModel ((baseChange (toAlgebraicClosure F)).mapIso α) a)

/-- The rational target has a relatively strongly regular point whenever it has a
point. In any rational chart the strong locus contains the rational points of a
nonempty Zariski open, which itself has a rational point. -/
def StrongTargetStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) θ)
    (S : EndoscopicSpace N.P α H) {ξ},
    IsConnectedReductive H → FiniteGeometricOuterOrder α → N.WeylCompatibility →
    Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ → S.IsInduced ξ →
    (Nonempty S.Fixed ↔ ∃ δ, StrongTarget N S δ) ∧
    ∀ (x : S.Fixed) (T : TwistedSpace (rationalPoints H) S.Fixed), S.Restricts T →
      ∃ V : Set H.X.left, IsOpen V ∧
        (∃ p : rationalPoints H, p.left (IsLocalRing.closedPoint F) ∈ V) ∧
        ∀ p : rationalPoints H, p.left (IsLocalRing.closedPoint F) ∈ V →
          StrongTarget N S (T.chart x p)

end Langlands.Endoscopy.MW
