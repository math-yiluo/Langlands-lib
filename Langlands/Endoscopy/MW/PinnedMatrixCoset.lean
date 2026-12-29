import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Rational.Characters
import Mathlib.LinearAlgebra.Semisimple

/-! # Conjugating a semisimple matrix in a pinned coset into torus coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
universe u

/-- A closed matrix realization detects semisimplicity in every representation.
In a coset implementing a pinned action by a finite order matrix, each
semisimple matrix is conjugate by the represented group into the torus coset. -/
def PinnedMatrixCosetStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {n : ℕ} (R : MatrixRepresentation G (Fin n)), IsClosedSubgroup R →
    (∀ p : rationalPoints G,
      Module.End.IsSemisimple (Matrix.toLin' (R.rationalMatrix p).val) →
      ∀ (m : ℕ) (S : MatrixRepresentation G (Fin m)),
        Module.End.IsSemisimple (Matrix.toLin' (S.rationalMatrix p).val)) ∧
    ∀ (P : SplitPinning G) (a : P.Iso P) (z : Matrix.GeneralLinearGroup (Fin n) k),
      (∃ m : ℕ, 0 < m ∧ z ^ m = 1) →
      (∀ p, z * R.rationalMatrix p * z⁻¹ = R.rationalMatrix (rationalPoints.map a.groupIso.hom p)) →
      ∀ s : Matrix.GeneralLinearGroup (Fin n) k, s * z⁻¹ ∈ R.rationalMatrix.range →
      Module.End.IsSemisimple (Matrix.toLin' s.val) →
      ∃ (x : rationalPoints G) (t : rationalPoints P.torus.toGrp),
        R.rationalMatrix x * s * (R.rationalMatrix x)⁻¹ =
          R.rationalMatrix (rationalPoints.map P.inclusion t) * z

end Langlands.Endoscopy.MW
