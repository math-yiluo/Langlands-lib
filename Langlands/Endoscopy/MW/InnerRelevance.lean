import Langlands.Endoscopy.MW.StrongTarget
import Langlands.Endoscopy.MW.RationalDiagram

/-! # Relevance for quasi-split groups with inner twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre SpaceNorm
attribute [local instance] SplitPinning.towerAffine

/-- For a quasi-split source with geometrically inner twist, the relatively
strongly regular targets are precisely the projection of the rational matching
pairs. Relevance is equivalent to existence of a rational target point. -/
def InnerRelevanceStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) θ)
    (S : EndoscopicSpace N.P α H) {ξ},
    IsQuasiSplit G → GeometricallyInner α → IsConnectedReductive H →
    N.WeylCompatibility → (∀ σ, GaloisSquare N σ) →
    Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ → S.IsInduced ξ →
    (∀ δ, StrongTarget N S δ ↔ ∃ p, (δ, p) ∈ D N S) ∧
    (Relevant N S ↔ Nonempty S.Fixed)

end Langlands.Endoscopy.MW
