import Langlands.Endoscopy.MW.ProductSpace

/-! # Central changes of parameters in a simultaneous realization -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data
attribute [local instance] geometricAffine
set_option maxHeartbeats 2000000

/-- Equality of the rational models, aligned norms, spaces, embedding and
matching sets, allowing the parameter and reference cocycle to change. -/
def LeviChart.ProductSpace.SameComparison {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    {C : MatrixChart d ρ θ} {A : LeviSpace θ}
    [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} {B : LeviChart C A p q}
    {a b : W → ComplexGL C.L.n} {D : EndoscopicDatum B.M.model a} {E : EndoscopicDatum C.L a}
    {D' : EndoscopicDatum B.M.model b} {E' : EndoscopicDatum C.L b}
    (Y : B.ProductSpace D E) (Z : B.ProductSpace D' E') : Prop :=
  Y.h = Z.h ∧ HEq Y.L Z.L ∧ HEq Y.l Z.l ∧ HEq Y.n.aligned Z.n.aligned ∧
    HEq Y.N.aligned Z.N.aligned ∧ HEq Y.U Z.U ∧ HEq Y.V Z.V ∧ HEq Y.embed Z.embed ∧
    HEq (SpaceNorm.D Y.n.aligned.N.chart Y.U) (SpaceNorm.D Z.n.aligned.N.chart Z.U) ∧
    HEq (SpaceNorm.D Y.N.aligned.N.chart Y.V) (SpaceNorm.D Z.N.aligned.N.chart Z.V) ∧
    (Y.Relevant ↔ Z.Relevant) ∧ (Y.CommonPair ↔ Z.CommonPair)

/-- Central multiplication at both levels preserves the rational comparison
when the two extensions are unchanged. -/
def ProductSpaceTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    {C : MatrixChart d ρ θ} {A : LeviSpace θ}
    [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} (B : LeviChart C A p q)
    {a b : W → ComplexGL C.L.n} (D : EndoscopicDatum B.M.model a) (E : EndoscopicDatum C.L a)
    (D' : EndoscopicDatum B.M.model b) (E' : EndoscopicDatum C.L b),
    D'.group = D.group → E'.group = E.group →
    ∀ z ∈ center B.M.model.toMatrixLGroup, D'.s = z * D.s →
    ∀ w ∈ center C.L.toMatrixLGroup, E'.s = w * E.s →
    ∀ Y : B.ProductSpace D E, ∃ Z : B.ProductSpace D' E', Y.SameComparison Z

end Langlands.Endoscopy.MW
