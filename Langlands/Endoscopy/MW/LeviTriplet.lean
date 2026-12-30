import Langlands.Endoscopy.MW.LeviChart
import Langlands.Endoscopy.MW.ChartCenter

/-! # Restricting the third entry of a twisted triplet to a rational Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter

attribute [local instance] geometricAffine

/-- The map to the Levi is injective on central Weil classes. It is given on
cocycles by precomposition on the torus and by equality in matrix coordinates. -/
def LeviTripletStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* Gal(AlgebraicClosure F/F)} (T : Triplet d ρ) {C : MatrixChart d ρ T.θ}
    {A : LeviSpace T.θ} [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} (B : LeviChart C A p q),
    ∃ (r : WeilCocycles d ρ →* WeilCocycles q ρ) (h : WeilClass d ρ →* WeilClass q ρ),
      Function.Injective r ∧ Function.Injective h ∧
      (∀ a w, ((r a).val w).val = ((a.val w).val).comp
        (p.push d q).toAddEquiv.toAddMonoidHom.toMultiplicative) ∧
      (∀ a, B.chart.matrixCocycle (r a) = C.matrixCocycle a) ∧
      (∀ a, h (centralClass _ _ a) = centralClass _ _ (r a)) ∧
      ∃ U : Triplet q ρ, U.θ = A.origin.actM ∧ U.a = h T.a ∧
        ∀ a, U.Represents (r a) ↔ T.Represents a

end Langlands.Endoscopy.MW
