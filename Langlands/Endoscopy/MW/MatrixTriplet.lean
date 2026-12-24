import Langlands.Endoscopy.MW.Triplet
import Langlands.Endoscopy.Generic.Semisimple
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Matrix coordinates for the twisted L-group of a triplet -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer Parameter

attribute [local instance] geometricAffine

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

/-- A faithful algebraic representation of the dual with matrices implementing the
Weil action and the dual twist. The Weil section is fixed by the twist. -/
structure MatrixChart (θ : G ≅ G) where
  L : Data.TwistedMatrixLGroup W
  R : MatrixRepresentation (DualGroup d) (Fin L.n)
  closed : IsClosedSubgroup R
  faithful : Function.Injective R.rationalMatrix
  σ : W →* ComplexGL L.n
  continuous : Continuous σ
  mem : ∀ g w, (g, w) ∈ L.group ↔ g * (σ w)⁻¹ ∈ R.rationalMatrix.range
  weil : ∀ w x, σ w * R.rationalMatrix x * (σ w)⁻¹ =
    R.rationalMatrix (dualWeilAction d ρ.toMonoidHom w x)
  twist : ∀ x, L.twist * R.rationalMatrix x * L.twist⁻¹ =
    R.rationalMatrix (dualPointTwist d θ x)
  commute : ∀ w, Commute L.twist (σ w)
  finite : ∃ n : ℕ, 0 < n ∧ L.twist ^ n = 1

/-- Existence of a closed matrix L-group with algebraic reductive dual and the
specified coordinates on both factors of the semidirect product. -/
def MatrixTripletStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (T : Triplet d ρ), ∃ C : MatrixChart d ρ T.θ,
      IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧ C.L.toMatrixLGroup.Algebraic ∧
      (∀ N : Subgroup C.L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) ∧
      C.L.dual = C.R.rationalMatrix.range ∧
      ∃ e : LGroup d ρ.toMonoidHom ≃* C.L.group,
        ∀ x, (e x).val = (C.R.rationalMatrix x.left * C.σ x.right, x.right)

end Langlands.Endoscopy.MW
