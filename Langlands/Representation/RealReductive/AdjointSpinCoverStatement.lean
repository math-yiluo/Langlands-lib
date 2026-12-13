import Langlands.Representation.RealReductive.CartanTraceForm
import Langlands.Representation.RealReductive.FiniteCover
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- A connected linear finite central cover lifting the adjoint action to even Clifford
units of reversion norm one for the regular trace form of the realization. -/
def AdjointSpinCoverStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  letI := moduleTopology ℝ (CliffordAlgebra Q)
  ConnectedSpace G →
  ∃ (B : Type u) (_ : Ring B) (_ : Algebra ℝ B) (_ : FiniteDimensional ℝ B)
    (_ : TopologicalSpace B) (_ : IsModuleTopology ℝ B)
    (H : Type v) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (S : RealReductiveGroup B H) (p : H →* G) (j : H →* CliffordAlgebra Q),
    ConnectedSpace H ∧ IsFiniteCentralCover p ∧ R.maximalCompact.comap p = S.maximalCompact ∧
    Continuous j ∧ ∀ h : H, CliffordAlgebra.involute (j h) = j h ∧
      CliffordAlgebra.reverse (j h) * j h = 1 ∧
      ∀ X : R.lieAlgebra,
        j h * CliffordAlgebra.ι Q X = CliffordAlgebra.ι Q (R.adjoint (p h) X) * j h

end Langlands.RealReductive
