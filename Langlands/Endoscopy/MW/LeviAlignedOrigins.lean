import Langlands.Endoscopy.MW.LeviNormSquare
import Langlands.Endoscopy.MW.LeviCorrection
import Langlands.Endoscopy.MW.LeviSpaceEmbedding

/-! # Alignment of the two origins for a matrix norm square -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data CentralFibre LeviNorm

attribute [local instance] geometricAffine

/-- A norm square realized on the target tori supplies aligned origins,
with only a central translation on the Levi side. -/
def LeviAlignedOriginsStatement : Prop :=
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
    ∃ (e : Origins n.P (geometricTwist A.origin.actM)) (u : Origins m.P (geometricTwist θ)),
      (∃ z : Subgroup.center (rationalPoints (geometricGroup A.M)), e.val = z.val * n.e) ∧
      AlignedOrigins A.normInclusion i n m e u

end Langlands.Endoscopy.MW
