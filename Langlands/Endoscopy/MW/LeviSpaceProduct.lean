import Langlands.Endoscopy.MW.LeviCorrespondence
import Langlands.Endoscopy.MW.LeviMatrixEmbedding

/-! # Simultaneous realization of the two twisted spaces of an endoscopic product -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data TransferFactor
open GaloisPointComparison LeviNorm

attribute [local instance] geometricAffine
set_option maxHeartbeats 1800000

/-- Pinned models of the given extensions on a standard Levi and its
ambient group, including norm comparisons on the associated spaces. -/
def LeviChart.SpaceProduct {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    {C : MatrixChart d ρ θ} {A : LeviSpace θ}
    [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} (B : LeviChart C A p q)
    {a : W → ComplexGL C.L.n} (D : EndoscopicDatum B.M.model a) (E : EndoscopicDatum C.L a) : Prop :=
  ∃ h : DiagramPinned F (AlgebraicClosure F), IsQuasiSplit h.group ∧ IsRationalSplitting h.pin ∧
    ∃ (S : MatrixRepresentation (complexDual h.datum) (Fin C.L.n)) (x : h.datum.X) (ν : h.datum.Y),
      PinnedMatrixModel h ρ.toMonoidHom E.group S ∧
      S.restrict (dualCocharacter h.datum x) = C.R.restrict (dualCocharacter (pinningDatum d) B.x) ∧
      ∃ L : LeviSpace (Iso.refl h.group), L.origin.z = 1 ∧ IsQuasiSplit L.M ∧
        ∃ (_ : IsAffineHom L.M.X.hom) (_ : LocallyOfFiniteType L.M.X.hom)
          (l : GaloisPinningData F (AlgebraicClosure F) L.M), IsRationalSplitting l ∧
          let r : DiagramPinned F (AlgebraicClosure F) := { group := L.M, pin := l }
          ∃ (f : DiagramStandardFace h r ν) (j : complexDual r.datum ⟶ complexDual h.datum),
            f.incl = L.m ∧
            (Dynamic.parabolic (CommGroupScheme.groupHom f.cochar ≫ h.pin.inclusion)).IsRepresentedBy L.i ∧
            IsClosedSubgroup j ∧
            (Dynamic.centralizer (dualCocharacter h.datum x)).IsRepresentedBy j ∧
            PinnedMatrixModel r ρ.toMonoidHom D.group (S.restrict j) ∧
            (∀ t : DualTorus r.datum, dualSection r.datum t ≫ j.hom.hom =
              dualSection h.datum (t.comp f.push.symm.toAddEquiv.toAddMonoidHom.toMultiplicative)) ∧
            Nonempty (MatrixNorm B.chart D l (S.restrict j)) ∧
            ∀ N : MatrixNorm B.chart D l (S.restrict j), ∃ P : MatrixNorm C E h.pin S,
              P.x = N.x ≫ B.j.hom.hom ∧ NormSquare f.push N P ∧
              ∃ U V e, Correspondence A L.toParabolicPair N.aligned.N.chart P.aligned.N.chart U V e

/-- Lift a simultaneous group realization of the product to twisted spaces. -/
def LeviSpaceProductStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
    {C : MatrixChart d ρ θ} {A : LeviSpace θ}
    [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} (B : LeviChart C A p q)
    {a : W → ComplexGL C.L.n} (D : EndoscopicDatum B.M.model a) (E : EndoscopicDatum C.L a),
    DenseRange ρ → FiniteGeometricOuterOrder θ →
    ∀ z ∈ center B.M.model.toMatrixLGroup, ProductAt D z E →
      let i := C.R.restrict (dualCocharacter (pinningDatum d) B.x)
      i.rationalMatrix.range ≤ D.dual → RealizesLeviInclusion ρ.toMonoidHom E.group D.group i →
      B.SpaceProduct D E

end Langlands.Endoscopy.MW
