import Langlands.Endoscopy.MW.MatrixNorm

/-! # The integral root lattice of a matrix norm -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality Data Parameter SimultaneousTransfer RootCentre
attribute [local instance] geometricAffine

/-- The cocharacter map of an actual torus restriction takes coroots into
the integral coroot span. On dual groups this gives the root lattice
condition for restriction of a matrix norm to centres. -/
def MatrixRootsStatement : Prop :=
  (∀ {k : Type} [Field k] {H G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (Q : SplitPinning H) (P : SplitPinning G) (f : H ⟶ G) (j : Q.torus ⟶ P.torus),
    Q.inclusion ≫ f = CommGroupScheme.groupHom j ≫ P.inclusion →
      ∀ i, Q.rootDatum.coroot i ≫ j ∈ P.rootDatum.corootSpan ℤ) ∧
  ∀ {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    (C : MatrixChart d ρ θ) {a : W → ComplexGL C.L.n} (D : EndoscopicDatum C.L a)
    (d' : GaloisPinningData F (AlgebraicClosure F) H)
    (S : MatrixRepresentation (DualGroup d') (Fin C.L.n)) (M : MatrixNorm C D d' S),
    S.rationalMatrix.range = D.dual →
      let N := M.aligned.N.chart
      PullsRoots N.P N.Q (CommGroupScheme.groupHom N.ξ)

end Langlands.Endoscopy.MW
