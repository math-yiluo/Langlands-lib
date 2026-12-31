import Langlands.Endoscopy.MW.LeviAlignedOrigins
import Langlands.Endoscopy.MW.LeviFixedAlignment

/-! # Embedding of induced spaces from a matrix norm square -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data CentralFibre SpaceNorm LeviNorm

attribute [local instance] geometricAffine

/-- For a closed immersion realizing the inclusion of target tori,
the matrix norm square gives an embedding with both torus isomorphisms. -/
def LeviMatrixEmbeddingStatement : Prop :=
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
    (i : J ⟶ H),
    NormSquare f N P →
    (∀ y, CommGroupScheme.groupHom y ≫ l.toSplitPinning.inclusion ≫
        (GroupScheme.baseChange (toAlgebraicClosure F)).map i =
      CommGroupScheme.groupHom (f y) ≫ h.toSplitPinning.inclusion) →
    let n := N.aligned.N.chart
    let m := P.aligned.N.chart
    ∀ (U : EndoscopicSpace n.P A.origin.actM J) (V : EndoscopicSpace m.P θ H) {ξ Ξ},
      U.IsInduced ξ → V.IsInduced Ξ → Independent n U → Independent m V →
      IsClosedSubgroup i → ∃ j, EmbeddingSquare A.normInclusion i n m U V j

end Langlands.Endoscopy.MW
