import Langlands.Endoscopy.MW.ProductSpace
import Langlands.Endoscopy.MW.ReverseReference
import Langlands.Endoscopy.MW.LeviTriplet

/-! # Rational placement and relevance of an embedded endoscopic Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter Generic Data
attribute [local instance] geometricAffine
set_option maxHeartbeats 2000000

section
variable {F : Type} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
  {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}

/-- A rational twisted Levi with the data identifying its dual inside the ambient model. -/
structure RationalLeviChart (C : MatrixChart d ρ θ) where
  A : LeviSpace θ
  [affine : IsAffineHom A.M.X.hom]
  [finiteType : LocallyOfFiniteType A.M.X.hom]
  p : AdaptedPinning (AlgebraicClosure F) A.toParabolicPair
  q : GaloisPinningData F (AlgebraicClosure F) A.M
  B : LeviChart C A p q

attribute [instance] RationalLeviChart.affine RationalLeviChart.finiteType

variable (C : MatrixChart d ρ θ) {b : WeilCocycles d ρ}
  {H : EndoscopicDatum C.L (C.matrixCocycle b)}

/-- The two commutants can be carried to the dual of a rational Levi space. -/
def DatumLevi.HasPlacement (I : DatumLevi H) : Prop :=
  ∃ (P : RationalLeviChart C) (x : ComplexGL C.L.n), I.Placement P.B.M x

/-- An elliptic restriction with its ambient product and both rational spaces. -/
structure DatumLevi.Recovery (I : DatumLevi H) (P : RationalLeviChart C) (x : ComplexGL C.L.n) where
  J : EndoscopicDatum C.L (C.matrixCocycle b)
  D : EndoscopicDatum P.B.M.model (C.matrixCocycle b)
  coordinates : I.Coordinates x J D
  spaces : P.B.ProductSpace D J

/-- Relevance at the actual cocycle requires both rational placement and a
rational strongly regular pair for the smaller space. -/
def DatumLevi.RelevantIn (I : DatumLevi H) : Prop :=
  ∃ (P : RationalLeviChart C) (x : ComplexGL C.L.n) (Y : I.Recovery C P x), Y.spaces.Relevant

variable {C} {P : RationalLeviChart C} {x : ComplexGL C.L.n} {I : DatumLevi H}

/-- The embedded pair, before passing to equivalence classes. -/
def DatumLevi.Recovery.pair (Y : I.Recovery C P x) : LeviPair C.L (C.matrixCocycle b) :=
  ⟨P.B.M.embedding, Y.D⟩

end

/-- Reverse endoscopy in one ambient chart for the whole triplet. The first
placement test uses the original embedded index even after changing reference. -/
def ReverseEndoscopyStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (ρ : W →ₜ* Gal(AlgebraicClosure F/F)), FiniteWeilDescent ρ →
    DenseRange ρ → ∀ T : Triplet d ρ, ∃ C : MatrixChart d ρ T.θ,
      (∀ A : LeviSpace T.θ, ∃ P : RationalLeviChart C, P.A = A) ∧
      (∀ P : RationalLeviChart C, ∃ U : Triplet P.q ρ, U.θ = P.A.origin.actM ∧
        ∀ b, T.Represents b → ∃ c, U.Represents c ∧ P.B.chart.matrixCocycle c = C.matrixCocycle b) ∧
      ∀ a, T.Represents a → ∀ E : EndoscopicDatum C.L (C.matrixCocycle a),
      ∃ b, T.Represents b ∧ C.matrixCocycle b = E.cocycle ∧
        ∃ H : EndoscopicDatum C.L (C.matrixCocycle b), H.group = E.group ∧ H.s = E.s ∧
          H.cocycle = C.matrixCocycle b ∧ ∃ t : DatumLevi E ≃ DatumLevi H, ∀ I : DatumLevi E,
            (t I).group = I.group ∧
            (∀ (P : RationalLeviChart C) (x : ComplexGL C.L.n),
              I.Placement P.B.M x ↔ Nonempty ((t I).Recovery C P x)) ∧
            (∀ (P Q : RationalLeviChart C) (x y : ComplexGL C.L.n)
              (Y : (t I).Recovery C P x) (Z : (t I).Recovery C Q y),
              Y.pair.IsEquivalence Z.pair (y * x⁻¹) ∧
              ∀ u, Y.pair.IsEquivalence Z.pair u ↔ u * (y * x⁻¹)⁻¹ ∈ Z.pair.aut) ∧
            ((t I).RelevantIn C ↔ ∃ P x, ∃ Y : (t I).Recovery C P x,
              Y.spaces.CommonPair ∧ SpaceNorm.Relevant Y.spaces.N.aligned.N.chart Y.spaces.V) ∧
            (¬ (t I).RelevantIn C ↔ ¬ I.HasPlacement C ∨
              (I.HasPlacement C ∧ ∀ P x, ∀ Y : (t I).Recovery C P x, ¬ Y.spaces.CommonPair))

end Langlands.Endoscopy.MW
