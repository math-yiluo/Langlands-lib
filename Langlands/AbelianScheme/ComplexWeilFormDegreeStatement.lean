import Langlands.AbelianScheme.ComplexWeilForm
import Langlands.AbelianScheme.IsogenySpecialization
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Integral period determinants compute complex isogeny degrees -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

open PolarizedFiniteLevel

/-- An integral form giving all the finite Weil pairings of an isogeny
into the dual has absolute determinant equal to the degree. -/
def ComplexWeilFormDegreeStatement : Prop :=
  ∀ (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
    (W : DualWitness A) (ε : ℤ), ε = 1 ∨ ε = -1 →
    ∀ (f : A ⟶ W.dual P), IsIsogeny f →
    ∀ E : LinearMap.BilinForm ℤ u.periodLattice, IsComplexWeilForm P u W ε f E →
    ∀ {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I ℤ u.periodLattice)
      (z : (W.dual P).X.left),
      (Matrix.of (fun i j => E (b i) (b j))).det.natAbs = (hom f).finrank z

end Langlands.AbelianScheme
