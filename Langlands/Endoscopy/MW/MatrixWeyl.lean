import Langlands.Endoscopy.MW.MatrixNorm
import Langlands.Endoscopy.MW.MatrixPinning
import Langlands.Endoscopy.MW.StarNorm

/-! # Weyl and star identities for the matrix norm -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality Data Parameter SimultaneousTransfer
attribute [local instance] geometricAffine

/-- The matrix norm lifts every endoscopic reflection to the fixed Weyl group.
An endoscopic lift implementing the pinned action at a Weil element gives a
fixed Weyl correction at its Galois image. Density extends the result to the
full Galois group when such lifts exist at all Weil elements. -/
def MatrixWeylStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    (C : MatrixChart d ρ θ) {a : W → ComplexGL C.L.n} (D : EndoscopicDatum C.L a)
    (d' : GaloisPinningData F (AlgebraicClosure F) H)
    (S : MatrixRepresentation (DualGroup d') (Fin C.L.n)) (M : MatrixNorm C D d' S),
    S.rationalMatrix.range = D.dual →
    PinnedWeyl.LiftsReflections d.toSplitPinning d'.toSplitPinning M.aligned.N.a M.aligned.N.f ∧
    (∀ (w : W) (g : ComplexGL C.L.n), (g, w) ∈ D.group →
        Implements S g (dualPinnedAction (pinningDatum d') (pinningStar d' (ρ w))) →
        CorrectsStar d d' M.aligned.N (ρ w)) ∧
    (DenseRange ρ → (∀ w : W, ∃ g, (g, w) ∈ D.group ∧
        Implements S g (dualPinnedAction (pinningDatum d') (pinningStar d' (ρ w)))) →
      ∀ σ, CorrectsStar d d' M.aligned.N σ)

end Langlands.Endoscopy.MW
