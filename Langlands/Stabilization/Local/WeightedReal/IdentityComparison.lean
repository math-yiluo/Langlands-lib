import Langlands.Stabilization.Local.WeightedReal.InducedWeightedTrace
import Langlands.Stabilization.Local.WeightedReal.PairedNormalization

/-! # Identity twist and the ordinary weighted trace on smooth tests -/

noncomputable section

open Filter MeasureTheory Langlands Langlands.Analysis Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace
open Langlands.Endoscopy Langlands.RealReductive Langlands.GMFamily
open Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization
open scoped Topology ContDiff Manifold NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v z r s

open PairedNormalization in
/-- With the identity twist the trace given by the paired operators is determined by the
ordinary regular µ formula on compact-finite tests, with its Haar scaling. -/
def HasIdentityComparison
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v,z} G) : Prop :=
  ∃ τ : TwistedAction (TwistedSpace.ofAut (MulEquiv.refl G)) 1 π, (∀ g, τ.op g = π.action g) ∧
    ∀ (μ : Measure G) [μ.IsHaarMeasure],
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI : T2Space G := R.isEmbedding.t2Space
    letI := R.secondCountableTopology
    letI := testTopology R.lieAlgebra G
    let K := R.maximalCompact
    let F : Submodule ℂ π.Space := kFiniteVectors π.toFrechet.linearRepresentation K
    let ρ : Representation ℂ K F := FiniteVectors.representation
      (π.toFrechet.linearRepresentation.comp K.subtype)
    let T := compactFiniteTests R.lieAlgebra (fun (k : K) (g : G) => (k : G)⁻¹ * g)
    let U := fun c : ℝ≥0 => integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action
      π.continuous_action (c • μ)
    ∃ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
      letI := ss
      let I := KFiniteDual.Block ρ
      let p := fun i : I => KFiniteDual.proj i
      ∃ hp : IsBlockFamily ρ p,
        letI := hp.fin
        ∃ ℓ : ∀ i, π.Space →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) ∧
        ∀ {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
          (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
        ∀ (D : Finset E), D ⊆ Φ → ∀ (r s : E → ℂ → ℂ) (x : StrongDual ℝ a),
          x ∈ regularAxis a D r s →
        ∀ {Y : I → Finset E → Type s} [∀ i S, NormedAddCommGroup (Y i S)]
          [∀ i S, InnerProductSpace ℂ (Y i S)]
          (N : ∀ i S, StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] Y i S),
          (∀ i, RankOneTransitions (H := ↥(p i).range) (K := Y i) Φ a (N i)) →
          (∀ i, ∀ S ∈ parabolics Φ a,
            AnalyticAt ℝ (fun Λ => (N i S (x + Λ)).toLinearIsometry.toContinuousLinearMap) 0 ∧
            AnalyticAt ℝ (fun Λ => (N i S (x + Λ)).symm.toLinearIsometry.toContinuousLinearMap) 0) →
          let C := fun i => regularBlock (H := ↥(p i).range) (K := Y i) a D r s (N i) x 1 1
          (∀ y ∈ Langlands.Archimedean.smoothVectors 𝓘(ℝ, R.lieAlgebra) π.action,
            HasRayValues Φ a ℓ C y) →
          let M := fun i => RegularWeight.weight (H := ↥(p i).range) (K := Y i) Φ a
            (forward (H := ↥(p i).range) (K := Y i) a D r (N i) x)
            (backward (H := ↥(p i).range) (K := Y i) a D s (N i) x)
          let Test := ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G
          let ordinary := fun c (f : Test) i => weightedBlock (V := ↥(p i).range)
            (limitOp (H := ↥(p i).range) Φ a (C i)) (actionOnType _ (ℓ i) (U c f))
          ∃ (A : Test →ₗ[ℂ] (π.Space →L[ℂ] π.Space)) (L : Test →ₗ[ℂ] ℂ),
            Continuous A ∧ Continuous L ∧
            (∀ f y i, ℓ i (A f y) = M i (ℓ i (U 1 f (τ.op 1 y)))) ∧
            (∀ f, IsTraceClass (A f) ∧ L f = operatorTrace (A f)) ∧
            (∀ f : T, FiniteDimensional ℂ (A f.val).toLinearMap.range) ∧
            ∀ c : ℝ≥0, (∀ f, HasSum (ordinary c f) ((c : ℂ) * L f)) ∧
              ∀ L' : Test →ₗ[ℂ] ℂ, Continuous L' → (∀ f : T, HasSum (ordinary c f.val) (L' f.val)) →
                L' = (c : ℂ) • L

/-- Comparison on normalized induction at a regular parameter. -/
def IdentityComparisonStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    σ.IsUnitary → IsAdmissibleFinite P.zeroLevi σ →
    HasIdentityComparison.{u,v,max v z,r,s} 𝔸 G R (P.normalizedInduction σ ν)

end Langlands.Stabilization.Local.WeightedReal
