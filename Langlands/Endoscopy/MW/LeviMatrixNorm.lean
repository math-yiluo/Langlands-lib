import Langlands.Endoscopy.MW.LeviChart
import Langlands.Endoscopy.MW.RationalProducts
import Langlands.Endoscopy.MW.MatrixNorm

/-! # Compatible matrix norms for a Levi datum and its products -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data

attribute [local instance] geometricAffine

/-- The square on cocharacters of the geometric tori. -/
def NormSquare {F : Type} [Field F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    {C : MatrixChart d ρ θ} {A : LeviSpace θ}
    [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} {B : LeviChart C A p q}
    {a : W → ComplexGL C.L.n} {D : EndoscopicDatum B.M.model a} {E : EndoscopicDatum C.L a}
    {h : GaloisPinningData F (AlgebraicClosure F) H} {l : GaloisPinningData F (AlgebraicClosure F) J}
    {R : MatrixRepresentation (DualGroup l) (Fin C.L.n)}
    {S : MatrixRepresentation (DualGroup h) (Fin C.L.n)}
    (f : (pinningDatum l).Y ≃ₗ[ℤ] (pinningDatum h).Y)
    (N : MatrixNorm B.chart D l R) (P : MatrixNorm C E h S) : Prop :=
  ∀ y : cocharacterLattice q.toSplitPinning.torus,
    f (y ≫ N.aligned.N.chart.ξ) = (p.push d q y) ≫ P.aligned.N.chart.ξ

/-- Extend any matrix norm on the Levi using the same conjugator. -/
def LeviMatrixNormStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    {C : MatrixChart d ρ θ} {A : LeviSpace θ}
    [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} (B : LeviChart C A p q)
    {a : W → ComplexGL C.L.n} (D : EndoscopicDatum B.M.model a) (E : EndoscopicDatum C.L a)
    (z : ComplexGL C.L.n), z ∈ center B.M.model.toMatrixLGroup → ProductAt D z E →
    (C.R.restrict (dualCocharacter (pinningDatum d) B.x)).rationalMatrix.range ≤ D.dual →
    ∀ (l : GaloisPinningData F (AlgebraicClosure F) J) (h : GaloisPinningData F (AlgebraicClosure F) H)
      (R : MatrixRepresentation (DualGroup l) (Fin C.L.n))
      (S : MatrixRepresentation (DualGroup h) (Fin C.L.n))
      (f : (pinningDatum l).Y ≃ₗ[ℤ] (pinningDatum h).Y),
      IsClosedSubgroup R → R.rationalMatrix.range = D.dual →
      IsClosedSubgroup S → S.rationalMatrix.range = E.dual →
      (∀ t : DualTorus (pinningDatum l), R.rationalMatrix (dualSection (pinningDatum l) t) =
        S.rationalMatrix (dualSection (pinningDatum h)
          (t.comp f.symm.toAddEquiv.toAddMonoidHom.toMultiplicative))) →
      Nonempty (MatrixNorm B.chart D l R) ∧ ∀ N : MatrixNorm B.chart D l R,
        ∃ P : MatrixNorm C E h S, P.x = N.x ≫ B.j.hom.hom ∧ NormSquare f N P

end Langlands.Endoscopy.MW
