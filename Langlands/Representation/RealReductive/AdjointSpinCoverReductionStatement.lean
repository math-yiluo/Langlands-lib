import Langlands.Representation.RealReductive.AdjointSpinCoverStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- A possibly disconnected adjoint lift in the joint universe suffices to obtain a
connected spin cover in the group universe. -/
def AdjointSpinCoverReductionStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)
    (B : Type u) [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    (H : Type (max u v)) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (S : RealReductiveGroup B H) (p : H →* G)
    (j : H →* CliffordAlgebra R.lieAlgebraTraceForm.toQuadraticMap) : Prop :=
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  letI := moduleTopology ℝ (CliffordAlgebra Q)
  Continuous p → Function.Surjective p → (p.ker : Set H).Finite →
  p.ker ≤ Subgroup.center H → R.maximalCompact.comap p = S.maximalCompact →
  Continuous j → (∀ h : H, CliffordAlgebra.involute (j h) = j h ∧
    CliffordAlgebra.reverse (j h) * j h = 1 ∧
    ∀ X : R.lieAlgebra,
      j h * CliffordAlgebra.ι Q X = CliffordAlgebra.ι Q (R.adjoint (p h) X) * j h) →
  AdjointSpinCoverStatement R

end Langlands.RealReductive
