import Langlands.Endoscopy.MW.AdaptedStar

/-! # Compatibility of pinned twists along a rational Levi space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.MW

/-- The two twists coincide on the torus of a pair of adapted pinnings. -/
abbrev AdaptedPinning.TwistCompatible {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {A : ParabolicPair G}
    [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A) {θ : G ≅ G} (o : A.Origin θ) : Prop :=
  p.Matches (pinnedTwist p.pin θ).val (pinnedTwist p.levi o.actM).val

/-- For every rational origin normalizing the pair, both pinned twists
induce the same lattice actions, compatibly with the embedding of Levi roots. -/
def AdaptedTwistStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {A : ParabolicPair G} [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A) (o : A.Origin θ), p.TwistCompatible o

end Langlands.Endoscopy.MW
