import Langlands.Stabilization.Local.WeightedReal.ClosedBlockWeight
import Langlands.Stabilization.Local.WeightedReal.InducedMultiplicity
import Langlands.Stabilization.Local.WeightedReal.RegularWeight
import Langlands.Stabilization.Local.WeightedReal.TwistedInduction
import Mathlib.Analysis.Meromorphic.Basic

/-! # Twisted weighted trace on normalized induction at regular parameters -/

noncomputable section

open Filter MeasureTheory Langlands Langlands.Analysis Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace
open Langlands.Endoscopy Langlands.RealReductive Langlands.GMFamily
open Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
open scoped Topology ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z r s

/-- Vectorwise meromorphic continuation on one regular line and compatibility
with the chamber actions on individual compact types. -/
def HasRayValues {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : Finset E) (a : Submodule ℝ E)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I : Type*} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (ℓ : ∀ i, V →L[ℂ] H i) (B : ∀ i, Finset E → StrongDual ℝ a → H i →L[ℂ] H i) (x : V) : Prop :=
  ∃ ξ ∈ regular Φ a, ∃ c : Finset E → ℝ → V,
    (∀ S ∈ parabolics Φ a, MeromorphicAt (c S) 0) ∧
    ∀ i, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ S ∈ parabolics Φ a, ℓ i (c S t) = B i S (t • ξ) (ℓ i x)

/-- For a twisted action on a Hilbert representation, regular intertwining maps on
compact types with meromorphic chamber values on smooth vectors give a
continuous weighted trace, with its convergent sum over types. -/
def HasRegularWeightedTraces
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v,z} G) : Prop :=
    ∀ (B : TwistedSpace G X) (χ : G →* ℂ) (τ : TwistedAction B χ π)
      (δ : X) (μ : Measure G) [μ.IsHaarMeasure],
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
    let U := fun f => (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action
      π.continuous_action μ f).comp (τ.op δ)
    ∃ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
      letI := ss
      let I := KFiniteDual.Block ρ
      let p := fun i : I => KFiniteDual.proj i
      ∃ hp : IsBlockFamily ρ p,
        letI := hp.fin
        ∃ ℓ : ∀ i, π.Space →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) ∧
        ∀ {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
          (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
        ∀ {Y : I → Finset E → Type s} [∀ i S, NormedAddCommGroup (Y i S)]
          [∀ i S, NormedSpace ℂ (Y i S)]
          (J : ∀ i S, StrongDual ℝ a → (p i).range →L[ℂ] Y i S)
          (J' : ∀ i S, StrongDual ℝ a → Y i S →L[ℂ] (p i).range),
          (∀ i, RegularWeight.RegularData (H := ↥(p i).range) Φ a (J i) (J' i)) →
          (∀ x ∈ Langlands.Archimedean.smoothVectors 𝓘(ℝ, R.lieAlgebra) π.action,
            HasRayValues Φ a ℓ (fun i =>
              RegularWeight.chamber (H := ↥(p i).range) a (J i) (J' i)) x) →
          let M := fun i => RegularWeight.weight (H := ↥(p i).range) Φ a (J i) (J' i)
          ∃ (A : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] (π.Space →L[ℂ] π.Space))
            (L : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] ℂ),
            Continuous A ∧ Continuous L ∧
            (∀ f x i, ℓ i (A f x) = M i (ℓ i (U f x))) ∧
            (∀ f, IsTraceClass (A f) ∧ L f = operatorTrace (A f) ∧
              HasSum (fun i => weightedBlock (V := ↥(p i).range) (M i)
                (actionOnType _ (ℓ i) (U f))) (L f)) ∧
            (∀ f : T, FiniteDimensional ℂ (A f.val).toLinearMap.range) ∧
            ∀ L' : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] ℂ, Continuous L' →
              (∀ f : T, L' f.val = L f.val) → L' = L

/-- Regular weighted trace formula for all twists of the normalized induction
of unitary admissible finite length data. -/
def InducedWeightedTraceStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    σ.IsUnitary → IsAdmissibleFinite P.zeroLevi σ →
    HasRegularWeightedTraces.{u,v,w,max v z,r,s} 𝔸 G X R (P.normalizedInduction σ ν)

end Langlands.Stabilization.Local.WeightedReal
