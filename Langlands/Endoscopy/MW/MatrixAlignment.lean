import Langlands.Endoscopy.Data.Basic
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.InnerAutomorphism

/-! # Aligning the dual tori by an inner change of the ambient representation -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Parameter Data
universe u

/-- Keep the endoscopic pinning fixed. With a suitable inner change of the
ambient realization the torus of the endoscopic dual is the intersection,
its centralizer in the ambient dual is the ambient torus, and the endoscopic
element induces the pinned twist on that torus. -/
def MatrixAlignmentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {G H : GroupScheme (Spec (CommRingCat.of ℂ))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (P : SplitPinning G) (Q : SplitPinning H)
    (R : MatrixRepresentation G (Fin L.n)) (S : MatrixRepresentation H (Fin L.n))
    (b : P.Iso P), IsClosedSubgroup R → IsClosedSubgroup S →
    R.rationalMatrix.range = L.dual → S.rationalMatrix.range = D.dual →
    (∃ m : ℕ, 0 < m ∧ L.twist ^ m = 1) →
    (∀ p, L.twist * R.rationalMatrix p * L.twist⁻¹ =
      R.rationalMatrix (rationalPoints.map b.groupIso.hom p)) →
    ∃ x : rationalPoints G,
      let R' := R.restrict (G.innerIso x).hom
      let A := R'.restrict P.inclusion
      let B := S.restrict Q.inclusion
      IsClosedSubgroup R' ∧ R'.rationalMatrix.range = L.dual ∧
      IsClosedSubgroup A ∧ IsClosedSubgroup B ∧
      B.rationalMatrix.range = A.rationalMatrix.range ⊓ D.dual ∧
      A.rationalMatrix.range = L.dual ⊓ Subgroup.centralizer (B.rationalMatrix.range : Set _) ∧
      ∀ t, D.s * A.rationalMatrix t * D.s⁻¹ =
        A.rationalMatrix (rationalPoints.map (CommGroupScheme.groupHom b.torusIso.hom) t)

end Langlands.Endoscopy.MW
