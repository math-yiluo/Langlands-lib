import Langlands.GroupScheme.Rational.BruhatFirstOrderStatement
import Langlands.GroupScheme.Reductive.Semisimple
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # A permutation determinant for the order of the torus in a rational Borel -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- The torus centralizing a maximal split torus of a semisimple group over
a finite field has an order given by a permutation determinant. The fixed
points count the simple relative roots of multiplicity one. -/
def SemisimpleTorusOrderStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsSemisimple G →
    ∀ (S T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffineHom T.toGrp.X.hom]
      (i : S.toGrp ⟶ G), IsMaximalSplitTorus i →
    ∀ (j : T.toGrp ⟶ G), IsMaximalTorus j → (torusCentralizer i).IsRepresentedBy j →
    ∀ (ν : cocharacterLattice S), IsGenericCocharacter i ν →
    ∃ σ : Equiv.Perm (Fin (Lie.dimension T.toGrp)),
      (Function.fixedPoints σ).ncard = multiplicityOneSimpleRootCount i ν ∧
      Nat.card (rationalPoints T.toGrp) =
        (Matrix.det (Nat.card k • 1 - σ.permMatrix ℤ)).natAbs

end Langlands.GroupScheme
