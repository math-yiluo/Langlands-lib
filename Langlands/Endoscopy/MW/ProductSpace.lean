import Langlands.Endoscopy.MW.LeviSpaceProduct
import Langlands.Endoscopy.MW.SpaceRelevance

/-! # Rational realizations of products in arbitrary Levi charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data TransferFactor
open GaloisPointComparison LeviNorm
attribute [local instance] geometricAffine
set_option maxHeartbeats 2000000

section
variable {F : Type} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
  {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
  {C : MatrixChart d ρ θ} {A : LeviSpace θ}
  [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
  {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
  {q : GaloisPinningData F (AlgebraicClosure F) A.M}

/-- A simultaneous realization with the two induced spaces and their embedding. -/
structure LeviChart.ProductSpace (B : LeviChart C A p q) {a : W → ComplexGL C.L.n}
    (D : EndoscopicDatum B.M.model a) (E : EndoscopicDatum C.L a) where
  h : DiagramPinned F (AlgebraicClosure F)
  quasi : IsQuasiSplit h.group
  splitting : IsRationalSplitting h.pin
  S : MatrixRepresentation (complexDual h.datum) (Fin C.L.n)
  model : PinnedMatrixModel h ρ.toMonoidHom E.group S
  L : LeviSpace (Iso.refl h.group)
  origin : L.origin.z = 1
  leviQuasi : IsQuasiSplit L.M
  [affine : IsAffineHom L.M.X.hom]
  [finiteType : LocallyOfFiniteType L.M.X.hom]
  l : GaloisPinningData F (AlgebraicClosure F) L.M
  leviSplitting : IsRationalSplitting l
  ν : h.datum.Y
  face : DiagramStandardFace h { group := L.M, pin := l } ν
  incl : face.incl = L.m
  j : DualGroup l ⟶ DualGroup h.pin
  closed : IsClosedSubgroup j
  leviModel : PinnedMatrixModel (F := F) (K := AlgebraicClosure F) { group := L.M, pin := l }
    ρ.toMonoidHom D.group (S.restrict j)
  n : MatrixNorm B.chart D l (S.restrict j)
  N : MatrixNorm C E h.pin S
  conjugator : N.x = n.x ≫ B.j.hom.hom
  square : NormSquare face.push n N
  U : EndoscopicSpace n.aligned.N.chart.P A.origin.actM L.M
  V : EndoscopicSpace N.aligned.N.chart.P θ h.group
  embed : U.Points → V.Points
  comparison : Correspondence A L.toParabolicPair n.aligned.N.chart N.aligned.N.chart U V embed

attribute [instance] LeviChart.ProductSpace.affine LeviChart.ProductSpace.finiteType

variable {B : LeviChart C A p q} {a : W → ComplexGL C.L.n}
  {D : EndoscopicDatum B.M.model a} {E : EndoscopicDatum C.L a}

/-- Relevance of the smaller datum in this realization. -/
def LeviChart.ProductSpace.Relevant (R : B.ProductSpace D E) : Prop :=
  SpaceNorm.Relevant R.n.aligned.N.chart R.U

/-- Existence of a rational strongly regular pair common to both spaces. -/
def LeviChart.ProductSpace.CommonPair (R : B.ProductSpace D E) : Prop :=
  SpaceNorm.CommonPair A R.L.toParabolicPair R.n.aligned.N.chart R.N.aligned.N.chart
    R.U R.V R.embed

end

/-- Any product in any rational Levi chart of a reductive ambient model
has a simultaneous realization, with a common pair test in each realization. -/
def ProductSpaceStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {ρ : W →ₜ* Gal(AlgebraicClosure F/F)} {C : MatrixChart d ρ θ}
    {A : LeviSpace θ} [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} (B : LeviChart C A p q),
    FiniteWeilDescent ρ → DenseRange ρ → FiniteGeometricOuterOrder θ →
    C.L.toMatrixLGroup.Algebraic → NoNormalUnipotents C.L.dual →
    ∀ (a : WeilCocycles d ρ) (D : EndoscopicDatum B.M.model (C.matrixCocycle a))
      (E : EndoscopicDatum C.L (C.matrixCocycle a)) (z : ComplexGL C.L.n),
      z ∈ center B.M.model.toMatrixLGroup → ProductAt D z E →
      B.SpaceProduct D E ∧ Nonempty (B.ProductSpace D E) ∧
        ∀ R : B.ProductSpace D E, (R.Relevant ↔ R.CommonPair) ∧
          (R.Relevant → SpaceNorm.Relevant R.N.aligned.N.chart R.V)

end Langlands.Endoscopy.MW
