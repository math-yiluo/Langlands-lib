import Langlands.Endoscopy.MW.LeviTriplet
import Langlands.Endoscopy.MW.ProductFiber

/-! # Endoscopic products attached to a rational Levi space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data

attribute [local instance] geometricAffine

/-- Transfer the datum to the prescribed ambient representative, keeping its
actual cocycle, and form the rational products with a uniform fiber count. -/
def LeviChart.Products {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* Gal(AlgebraicClosure F/F)} (T : Triplet d ρ) {C : MatrixChart d ρ T.θ}
    {A : LeviSpace T.θ} [IsAffineHom A.M.X.hom] [LocallyOfFiniteType A.M.X.hom]
    {p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair}
    {q : GaloisPinningData F (AlgebraicClosure F) A.M} (B : LeviChart C A p q)
    (U : Triplet q ρ) (m : ℝ) : Prop :=
  ∀ a : WeilCocycles d ρ, T.Represents a → ∀ b : WeilCocycles q ρ, U.Represents b →
    ∃ e : EndoscopicDatum B.M.model (B.chart.matrixCocycle b) ≃
        EndoscopicDatum B.M.model (C.matrixCocycle a),
      (∀ D, (e D).group = D.group ∧ (e D).s = D.s ∧ (e D).cocycle = D.cocycle ∧
        ((e D).IsElliptic ↔ D.IsElliptic)) ∧
      (∀ D E g, (e D).IsEquivalence (e E) g ↔ D.IsEquivalence E g) ∧
      ∀ D, RationalProducts ρ.toMonoidHom (C.R.restrict (dualCocharacter (pinningDatum d) B.x))
        (e D) ∧ ∀ z ∈ center B.M.model.toMatrixLGroup, ∀ w ∈ B.M.fixedCenter,
          ∀ E : EndoscopicDatum C.L (C.matrixCocycle a), ProductAt (e D) (w * z) E →
            (B.M.productFiber (e D) z E).Nonempty ∧ (B.M.productFiber (e D) z E).Finite ∧
            (Nat.card (B.M.productFiber (e D) z E) : ℝ) = m ∧
            ∀ u ∈ B.M.productFiber (e D) z E, u ∈ B.M.ellipticClasses (e D) z ↔ E.IsElliptic

/-- Simultaneous products for all rational Levi spaces, with determinant on
the quotient of the real fixed flat of the corresponding dual face. -/
def LeviProductsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (ρ : W →ₜ* Gal(AlgebraicClosure F/F)), FiniteWeilDescent ρ →
    DenseRange ρ → ∀ T : Triplet d ρ, ∃ C : MatrixChart d ρ T.θ,
      IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧ C.L.toMatrixLGroup.IsReductiveModel ∧
      ∀ A : LeviSpace T.θ,
        letI := A.levi.isConnectedReductive.isAffineHom
        letI := A.levi.isConnectedReductive.smooth
        ∃ p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair,
          ∀ q : GaloisPinningData F (AlgebraicClosure F) A.M,
          ∃ (B : LeviChart C A p q) (U : Triplet q ρ), U.θ = A.origin.actM ∧
            (∀ a : WeilCocycles d ρ, T.Represents a ↔ ∃ b : WeilCocycles q ρ,
              U.Represents b ∧ B.chart.matrixCocycle b = C.matrixCocycle a) ∧
            let φ := (pinningStar d).comp ρ.toMonoidHom
            ∃ (_ : Finite φ.range) (S : StandardLevi (pinningDatum d) φ.range) (t : LeviTwist S)
              (δ : Module.End ℝ (S.realSpace ⧸ t.removed)),
              S.ρ = φ.range.subtype ∧ S.J = {r ∈ (pinningDatum d).simple |
                (pinningDatum d).datum.coroot' r B.x = 0} ∧ t.θ = (pinnedTwist d T.θ)⁻¹ ∧
              (∀ u, δ (t.removed.mkQ u) = t.removed.mkQ (u - t.rotate u)) ∧
              B.Products T U |LinearMap.det δ|

end Langlands.Endoscopy.MW
