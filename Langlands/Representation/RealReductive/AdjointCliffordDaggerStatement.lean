import Langlands.Representation.RealReductive.CartanTraceForm
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- The positive involution on a linear realization induces a positive involution on
the Clifford algebra of the regular trace form on its Lie algebra. -/
def AdjointCliffordDaggerStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  ∃ d : Langlands.Shimura.AlgebraInvolution ℝ (CliffordAlgebra Q),
    d.IsPositive ∧ ∀ X : R.lieAlgebra,
      d (CliffordAlgebra.ι Q X) = CliffordAlgebra.ι Q (R.daggerLie X)

end Langlands.RealReductive
