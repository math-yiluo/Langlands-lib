import Langlands.Stabilization.Local.WeightedReal.InducedSobolev
import Langlands.Stabilization.Local.WeightedReal.BlockSobolev

/-! # Isotypic norm criterion in the common compact picture -/

noncomputable section

open Langlands Langlands.Analysis Langlands.Analysis.IsotypicBlockTrace
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
  Langlands.RealReductive Langlands.RealReductive.InfinitesimalBound
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Any prescribed inducing multiplicity bound transfers to common induction.
The same compact Casimir scalars test arbitrary maximal block graphs at every exponent. -/
def InducedBlocksStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup),
    σ.IsUnitary → IsAdmissibleFinite P.zeroLevi σ →
    (∀ ν : P.ComplexDual, ∀ C : ℝ, HasKTypeMultiplicityBound P.zeroLevi σ C →
      HasKTypeMultiplicityBound R (commonInduction P σ ν) C) ∧
    ∀ (l : ℕ) (Y : Module.Basis (Fin l) ℝ R.lieAlgebra) (s : Fin l → ℝ), IsAdapted Y s →
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.lieGroup (minSmoothness ℝ 3)
    let K := R.maximalCompact
    let π := P.normalizedInduction σ 0
    let F : Submodule ℂ π.Space := kFiniteVectors π.toFrechet.linearRepresentation K
    let ρ : Representation ℂ K F := FiniteVectors.representation
      (π.toFrechet.linearRepresentation.comp K.subtype)
    let z := 1 - R.casimir Y (kWeight s)
    let Z := SmoothVectorManifold.envelopingAction 𝓘(ℝ, R.lieAlgebra) π.action
      (R.expChartEnvelopingEquiv z)
    ∃ ha : IsAdmissibleLC π.action K,
      let j := Submodule.inclusion (R.compactFinite_le_smoothVectors π ha)
      ∀ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
        letI := ss
        let I := KFiniteDual.Block ρ
        let p := fun i : I => KFiniteDual.proj i
        ∀ hp : IsBlockFamily ρ p,
          letI := hp.fin
          ∃ c : I → ℝ, (∀ i, 1 ≤ c i) ∧
            (∀ i (x : (p i).range), Z (j x.val) = (c i : ℂ) • j x.val) ∧
          ∀ ℓ : ∀ i, π.Space →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) →
          ∀ (M : ∀ i, (p i).range →L[ℂ] (p i).range)
            (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space),
            (∀ x y : π.Space, (∃ h : x ∈ D, W ⟨x, h⟩ = y) ↔ ∀ i, ℓ i y = M i (ℓ i x)) →
          ∀ (ν : P.ComplexDual) (n : ℕ) (b : ℝ), 0 ≤ b →
            (FiniteSobolevBound R (commonInduction P σ ν) D W (z ^ n) b ↔
              ∀ i, ‖M i‖ ≤ b * c i ^ n)

end Langlands.Stabilization.Local.WeightedReal
