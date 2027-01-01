import Langlands.Endoscopy.MW.LeviProducts
import Langlands.Endoscopy.MW.LeviSpaceProduct

/-! # Endoscopy for Levi spaces of a triplet -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data

attribute [local instance] geometricAffine
set_option maxHeartbeats 1800000

/-- One ambient chart for all Levi spaces, with the induced triplets, central
products, fiber counts and realizations of the associated endoscopic spaces. -/
def LeviEndoscopyStatement : Prop :=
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
              B.Products T U |LinearMap.det δ| ∧
              ∀ a : WeilCocycles d ρ, T.Represents a →
                ∀ D : EndoscopicDatum B.M.model (C.matrixCocycle a),
                  RationalProducts ρ.toMonoidHom
                    (C.R.restrict (dualCocharacter (pinningDatum d) B.x)) D ∧
                  ∀ z ∈ center B.M.model.toMatrixLGroup,
                    ∀ E : EndoscopicDatum C.L (C.matrixCocycle a), ProductAt D z E →
                      B.SpaceProduct D E

end Langlands.Endoscopy.MW
