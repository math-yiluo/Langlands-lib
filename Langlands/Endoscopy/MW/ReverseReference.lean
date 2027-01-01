import Langlands.Endoscopy.MW.ReverseCoordinates
import Langlands.Endoscopy.MW.MatrixCentre

/-! # Reverse coordinates for any representative of a triplet class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer Parameter Generic Data

attribute [local instance] geometricAffine

/-- Reindex the datum and its embedded Levis at the actual cocycle,
retaining the placement test for the original embedded index. -/
def ReverseReferenceStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* Gal(AlgebraicClosure F/F)} (T : Triplet d ρ) (C : MatrixChart d ρ T.θ)
    (a : WeilCocycles d ρ), T.Represents a → ∀ E : EndoscopicDatum C.L (C.matrixCocycle a),
    ∃! b : WeilCocycles d ρ, T.Represents b ∧ C.matrixCocycle b = E.cocycle ∧
      ∃! H : EndoscopicDatum C.L (C.matrixCocycle b), H.group = E.group ∧ H.s = E.s ∧
        H.cocycle = C.matrixCocycle b ∧ H.aut = E.aut ∧ (H.IsElliptic ↔ E.IsElliptic) ∧
        ∃! t : DatumLevi E ≃ DatumLevi H, ∀ I : DatumLevi E,
          (t I).group = I.group ∧ (t I).reverseGroup = I.reverseGroup ∧
          (t I).reverseSpace = I.reverseSpace ∧
          ∀ M : DualSubgroup C.L, M.IsJointLevi → ∀ x : ComplexGL C.L.n,
            I.Placement M x ↔ ∃ (J : EndoscopicDatum C.L (C.matrixCocycle b))
              (D : EndoscopicDatum M.model (C.matrixCocycle b)), (t I).Coordinates x J D

end Langlands.Endoscopy.MW
