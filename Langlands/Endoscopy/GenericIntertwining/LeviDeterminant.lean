import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Basic

/-! # The determinant of the Levi part on a weight space -/

namespace Langlands.Endoscopy.GenericIntertwining

namespace LiftScalar

universe t u v

/-- The diagonal of the Levi action in an adapted basis, with absolute
coroots indexing the diagonal entries of a single weight space. -/
def HasWeights {T : Type t} [AddCommGroup T] {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
    (m : Module.End ℂ Y) (torus : T →+ Additive ℂˣ) (s : Finset T) : Prop :=
  ∃ (f : Fin s.card ≃ ↥s) (b : Module.Basis (Fin s.card) ℂ Y),
    (LinearMap.toMatrix b b m).IsUpperTriangular ∧
    ∀ j, LinearMap.toMatrix b b m j j = ((torus (f j).val).toMul : ℂ)

/-- The action at one Weil element is the Levi action times the pinned
action transported by a linear equivalence. -/
def LeviPart {T : Type t} [AddCommGroup T] {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type v} [AddCommGroup Z] [Module ℂ Z]
    (A : Module.End ℂ Y) (P : Module.End ℂ Z) (torus : T →+ Additive ℂˣ) (s : Finset T) : Prop :=
  ∃ (j : Z ≃ₗ[ℂ] Y) (m : Module.End ℂ Y), A = m * j.conj P ∧ HasWeights m torus s

/-- The two contributions to the parameter determinant at the chosen element. -/
def LeviDeterminantStatement : Prop :=
  ∀ {T : Type t} [AddCommGroup T] {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type v} [AddCommGroup Z] [Module ℂ Z]
    (A : Module.End ℂ Y) (P : Module.End ℂ Z) (torus : T →+ Additive ℂˣ) (s : Finset T),
    LeviPart A P torus s → LinearMap.det A = ((torus (∑ α ∈ s, α)).toMul : ℂ) * LinearMap.det P

end LiftScalar

end Langlands.Endoscopy.GenericIntertwining
