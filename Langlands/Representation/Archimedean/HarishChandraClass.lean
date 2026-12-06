import Langlands.Geometry.Manifold.SmoothGroupConjugation
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Real Lie groups of the Harish-Chandra class -/

noncomputable section

open Langlands.Geometry.Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

universe uE uH uG

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type uG} [Group G] [TopologicalSpace G] [ChartedSpace H G]

/-- The scalar extension of the tangent Lie algebra at the identity of `G`. -/
abbrev ComplexGroupLieAlgebra (G : Type uG) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] := ℂ ⊗[ℝ] GroupLieAlgebra I G

/-- The scalar extension of the derivative of conjugation by `g` at the identity. -/
def complexGroupAdjoint (g : G) : Module.End ℂ (ComplexGroupLieAlgebra I G) :=
  (groupTangentConjugation I g).toLinearMap.baseChange ℂ

section FiniteDimensional

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- In a complex basis the adjoint operator of each group element is a finite product of
exponentials of maps `ad X`. These exponentials generate the connected complex adjoint group. -/
def HasInnerComplexAdjoint : Prop :=
  let b := (Module.finBasis ℝ (GroupLieAlgebra I G)).baseChange ℂ
  ∀ g : G, ∃ Xs : List (ComplexGroupLieAlgebra I G),
    LinearMap.toMatrix b b (complexGroupAdjoint I g) =
      (Xs.map fun X => NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ _ X))).prod

/-- The connected analytic derived subgroup, expressed as the commutator subgroup of the
identity component. For a reductive Lie algebra this has Lie algebra `[𝔤, 𝔤]`. -/
def identityComponentDerivedSubgroup (G : Type uG) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Subgroup G :=
  (commutator ↥(Subgroup.connectedComponentOfOne G)).map
    (Subgroup.connectedComponentOfOne G).subtype

/-- The Harish-Chandra class of real Lie groups, as in Bouaziz (1994), §1.2,
following Varadarajan (1977), Part II, §1.1. -/
def IsHarishChandraClass : Prop :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  LieAlgebra.radical ℝ (GroupLieAlgebra I G) = LieAlgebra.center ℝ (GroupLieAlgebra I G) ∧
    Finite (ConnectedComponents G) ∧ HasInnerComplexAdjoint (G := G) I ∧
    Finite (Subgroup.center ↥(identityComponentDerivedSubgroup G))

end FiniteDimensional

end Langlands.Archimedean
