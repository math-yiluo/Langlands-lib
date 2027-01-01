import Langlands.Endoscopy.MW.LocalCharacters
import Langlands.Endoscopy.MW.BasedTransport

/-! # Invariance of the character under a change of pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
attribute [local instance] geometricAffine

/-- Based transport for the identity respects the projection to the algebraic
fundamental group. Central cocycles related by this transport give equal
characters for any one torus law. -/
def PinningCharactersStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (p q : GaloisPinningData F (AlgebraicClosure F) G),
    let e := basedTransport p.toSplitPinning q.toSplitPinning (Iso.refl _)
    (∀ y, pinnedProjection hG p (e.coweightMap y) = pinnedProjection hG q y) ∧
    ∀ [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
      [SecondCountableTopology F] {W : Type} [Group W] [TopologicalSpace W]
      (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (L : TorusLaw ρ)
      (a : WeilCocycles p ρ) (b : WeilCocycles q ρ),
      (∀ w y, (b.val w).val (ofAdd y) = (a.val w).val (ofAdd (e.coweightMap y))) →
        L.pinned hG p (centralClass _ _ a) = L.pinned hG q (centralClass _ _ b)

end Langlands.Endoscopy.MW
