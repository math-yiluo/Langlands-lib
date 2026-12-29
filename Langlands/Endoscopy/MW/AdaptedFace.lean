import Langlands.Endoscopy.MW.AdaptedTwist
import Langlands.Endoscopy.MW.BasedTransport

/-! # Invariant dual cocharacter for a rational twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.MW

attribute [local instance] starActionBaseChangeAffine

/-- The identification of the adapted based root datum with that of a supplied pinning. -/
def AdaptedPinning.transport {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {A : ParabolicPair G}
    [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A) (d : GaloisPinningData F (AlgebraicClosure F) G) :
    RootPairing.Equiv p.pin.rootDatum d.rootDatum :=
  basedTransport p.pin.toSplitPinning d.toSplitPinning (Iso.refl _)

/-- In the supplied pinning there is a dominant character, fixed by the star action
and inverse pinned twist, whose dual zero roots are exactly the transported Levi roots. -/
def AdaptedFaceStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {A : ParabolicPair G} [IsAffineHom G.X.hom] [IsAffineHom A.M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType A.M.X.hom]
    (p : AdaptedPinning (AlgebraicClosure F) A) (_ : A.Origin θ)
    (d : GaloisPinningData F (AlgebraicClosure F) G),
    ∃ x : characterLattice d.toSplitPinning.torus,
      (∀ i ∈ d.base.support, 0 ≤ d.rootDatum.coroot' i x) ∧
      (∀ i, d.rootDatum.coroot' ((p.transport d).indexEquiv i) x = 0 ↔
        p.pin.rootDatum.root' i p.ν = 0) ∧
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (d.starAction σ).val.weightEquiv x = x) ∧
      ((pinnedTwist d θ)⁻¹).val.weightEquiv x = x

end Langlands.Endoscopy.MW
