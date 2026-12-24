import Langlands.Endoscopy.MW.MatrixTriplet

/-! # Central cocycles in a matrix chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer Parameter

attribute [local instance] geometricAffine

namespace MatrixChart
variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} {θ : G ≅ G}
  (C : MatrixChart d ρ θ)

/-- The dual torus inside the chosen matrix representation. -/
def torusMatrix : DualTorus (pinningDatum d) →* ComplexGL C.L.n :=
  C.R.rationalMatrix.comp (dualSection (pinningDatum d))

/-- Matrix values of the prescribed central cocycle. -/
def matrixCocycle (a : WeilCocycles d ρ) (w : W) : ComplexGL C.L.n :=
  C.R.rationalMatrix (centralPoint d (a.val w))

end MatrixChart

/-- The pinned and matrix descriptions agree on the full center, continuous cocycles
and the relation of being cohomologous. -/
def MatrixCentreStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} {θ : G ≅ G}
    (C : MatrixChart d ρ θ),
      Function.Injective C.torusMatrix ∧
      (dualCentre (pinningDatum d)).map C.torusMatrix = Data.center C.L.toMatrixLGroup ∧
      (∃ Z : CentreCoordinates (pinningDatum d) (weilCentreAction d ρ) C.L.toMatrixLGroup,
        ∀ z, (Z.equiv z).val = C.torusMatrix z.val) ∧
      (∀ f : W → ComplexGL C.L.n, Data.IsCocycle C.L.toMatrixLGroup f ↔
        ∃! a : WeilCocycles d ρ, C.matrixCocycle a = f) ∧
      ∀ a b : WeilCocycles d ρ, centralClass _ _ a = centralClass _ _ b ↔
        Data.Cohomologous C.L.toMatrixLGroup (C.matrixCocycle a) (C.matrixCocycle b)

end Langlands.Endoscopy.MW
