import Langlands.Endoscopy.Data.Basic
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Torus.Lattice
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Rational.Characters

/-! # The invariant cocharacters of an aligned matrix torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Parameter Data
universe u

/-- If a represented torus meets the endoscopic dual group in the represented
second torus, its invariant cocharacters are exactly those of the second torus. -/
def MatrixFixedTorusStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {T U : CommGroupScheme (Spec (CommRingCat.of ℂ))},
    IsSplitTorus T.toGrp → IsSplitTorus U.toGrp →
    ∀ (A : MatrixRepresentation T.toGrp (Fin L.n)) (B : MatrixRepresentation U.toGrp (Fin L.n))
      (r : T ≅ T), IsClosedSubgroup A → IsClosedSubgroup B →
    A.rationalMatrix.range ≤ L.dual →
    B.rationalMatrix.range = A.rationalMatrix.range ⊓ D.dual →
    (∀ t, D.s * A.rationalMatrix t * D.s⁻¹ =
      A.rationalMatrix (rationalPoints.map (CommGroupScheme.groupHom r.hom) t)) →
    ∃ j : U ⟶ T, IsClosedSubgroup (CommGroupScheme.groupHom j) ∧ Mono j ∧
      CommGroupScheme.groupHom j ≫ A = B ∧ j ≫ r.hom = j ∧
      ∀ ν : cocharacterLattice T, (∃ ν₀ : cocharacterLattice U, ν₀ ≫ j = ν) ↔ ν ≫ r.hom = ν

end Langlands.Endoscopy.MW
