import Langlands.Endoscopy.MW.LeviMatrixNorm
import Langlands.Endoscopy.MW.LeviCentralOrigin

/-! # A geometric square of the tori in two Levi norm diagrams -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data

attribute [local instance] geometricAffine

/-- Realize the target lattice comparison and the norm square by torus
morphisms, and evaluate both compatibilities on geometric points. -/
def LeviNormSquareStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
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
    (N : MatrixNorm B.chart D l R) (P : MatrixNorm C E h S)
    (i : J ⟶ H) (s : q.toSplitPinning.torus ≅ d.toSplitPinning.torus),
    NormSquare f N P →
    (∀ y : cocharacterLattice q.toSplitPinning.torus, y ≫ s.hom = p.push d q y) →
    (∀ y, CommGroupScheme.groupHom y ≫ l.toSplitPinning.inclusion ≫
        (GroupScheme.baseChange (toAlgebraicClosure F)).map i =
      CommGroupScheme.groupHom (f y) ≫ h.toSplitPinning.inclusion) →
    let n := N.aligned.N.chart
    let m := P.aligned.N.chart
    let j := (GroupScheme.baseChange (toAlgebraicClosure F)).map i
    ∃ r : l.toSplitPinning.torus ≅ h.toSplitPinning.torus,
      (∀ y : cocharacterLattice l.toSplitPinning.torus, y ≫ r.hom = f y) ∧
      l.toSplitPinning.inclusion ≫ j = CommGroupScheme.groupHom r.hom ≫ h.toSplitPinning.inclusion ∧
      n.ξ ≫ r.hom = s.hom ≫ m.ξ ∧
      (∀ v, rationalPoints.map j (n.targetT v) =
        m.targetT (rationalPoints.map (CommGroupScheme.groupHom r.hom) v)) ∧
      ∀ t, rationalPoints.map (CommGroupScheme.groupHom r.hom) (n.ξPoints t) =
        m.ξPoints (rationalPoints.map (CommGroupScheme.groupHom s.hom) t)

end Langlands.Endoscopy.MW
