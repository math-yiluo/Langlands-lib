import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe w

/-- A continuous equivalence with a unitary irreducible matrix model identifies the
Harish-Chandra actions through the compact subgroup and complexified Lie algebra coordinates. -/
def ComplexGroupHarishChandraComparisonStatement : Prop :=
  ∀ (n : ℕ) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
    ∀ (eP : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool),
    (∀ (z : ℂ) (X : R.lieAlgebra),
      eP (z ⊗ₜ[ℝ] X) = z • complexification (X : MatrixAlgebra n)) →
    (∀ X : R.lieAlgebra,
      IsComplexTangent (fun t => R.exp (t • X)) (X : MatrixAlgebra n)) →
    ∀ (P : ComplexGroupRepresentation n) (V : HilbertRepresentation.{0, w} (ComplexGroup n))
      (U : V.Space ≃L[ℂ] P.Space),
    (∀ g x, U (V.action g x) = P.action g (U x)) →
    ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
      (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
    IsHarishChandraModuleOf R V.toFrechet ρ dρ →
    R.maximalCompact = (compactInvolution n).unitary ∧
    IsAdmissibleLC V.action R.maximalCompact ∧ IsTopologicallyIrreducibleLC V.action ∧
    ∃ E : harishChandraSpace R V.toFrechet ≃ₗ[ℂ] (complexFinite n P.action).toSubmodule,
      (∀ x, (E x : P.Space) = U (x : V.toFrechet.Space)) ∧
      (∀ k x, (E (ρ k x) : P.Space) = P.action (k : ComplexGroup n) (E x : P.Space)) ∧
      (∀ Z x, E (dρ Z x) = P.lie (eP Z) (E x))

end Langlands.RealReductive
