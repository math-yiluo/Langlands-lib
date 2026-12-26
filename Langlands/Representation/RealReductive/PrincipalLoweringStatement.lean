import Langlands.Representation.RealReductive.MinimalParabolicSimpleCoordinates

/-! # A lowering operator from a sum of negative simple restricted root vectors -/

namespace Langlands.RealReductive.ParabolicPair

universe u v

/-- For the split grading giving each simple root degree one, a sum of
nonzero vectors in all negative simple root spaces acts injectively by
commutator on each positive homogeneous piece of the ambient algebra. -/
def PrincipalLowering : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R), P.IsMinimal →
    ∀ (D : P.splitPart), D ∈ P.centralSplitOrthogonal →
      (∀ i : P.simpleRestrictedRoots, (i : Module.Dual ℝ P.splitPart) D = 1) →
    ∀ (X : P.simpleRestrictedRoots → 𝔸), (∀ i, X i ∈ P.rootSpace i.val) →
      (∀ i, X i ≠ 0) → ∀ (t : ℝ), 0 < t → ∀ Y : 𝔸,
        adOp (D : 𝔸) Y = t • Y → adOp (∑ i, R.dagger (X i)) Y = 0 → Y = 0

end Langlands.RealReductive.ParabolicPair
