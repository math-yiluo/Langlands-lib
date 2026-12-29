import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.HarishChandraManifoldEnvelopingAction
import Langlands.Stabilization.Local.WeightedReal.KTypeTrace

/-! # The positive shifted compact Casimir on smooth compact types -/

noncomputable section

open Langlands Langlands.Analysis Langlands.Analysis.IsotypicBlockTrace
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
  Langlands.RealReductive Langlands.RealReductive.InfinitesimalBound
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On each compact isotypic block, one minus the sum of the squares in the compact
basis directions acts on smooth vectors by a real scalar at least one. -/
def CompactCasimirStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (N : ℕ) (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (s : Fin N → ℝ), IsAdapted Y s →
    ∀ (π : HilbertRepresentation.{v,w} G), π.IsUnitary →
    ∀ ha : IsAdmissibleLC π.action R.maximalCompact,
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.lieGroup (minSmoothness ℝ 3)
    let K := R.maximalCompact
    let F : Submodule ℂ π.Space := kFiniteVectors π.toFrechet.linearRepresentation K
    let ρ : Representation ℂ K F := FiniteVectors.representation
      (π.toFrechet.linearRepresentation.comp K.subtype)
    let j := Submodule.inclusion (R.compactFinite_le_smoothVectors π ha)
    ∀ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
      letI := ss
      let I := KFiniteDual.Block ρ
      let p := fun i : I => KFiniteDual.proj i
      IsBlockFamily ρ p →
      let z := 1 - R.casimir Y (kWeight s)
      let Z := SmoothVectorManifold.envelopingAction 𝓘(ℝ, R.lieAlgebra) π.action
        (R.expChartEnvelopingEquiv z)
      ∃ c : I → ℝ, (∀ i, 1 ≤ c i) ∧
        ∀ i (x : (p i).range), Z (j x.val) = (c i : ℂ) • j x.val

end Langlands.Stabilization.Local.WeightedReal
