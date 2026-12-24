import Langlands.Stabilization.Local.WeightedReal.ContinuedWeight
import Langlands.Stabilization.Local.WeightedReal.MeromorphicChambers
import Langlands.Stabilization.Local.WeightedReal.RayWeight

/-! # Smooth twisted trace at arbitrary unitary base parameters -/

noncomputable section

open Filter MeasureTheory Langlands Langlands.Analysis Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace
open Langlands.Endoscopy Langlands.RealReductive Langlands.GMFamily
open Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight
open scoped Topology ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z r s t q

/-- A vector in a fixed model of the target chamber has a weak continuation
whose images under a fixed return map have the prescribed type projections.
The base parameter itself may lie on an excluded divisor. -/
def IsMeromorphicShift {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : Finset E) (a : Submodule ℝ E)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I : Type*} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (ℓ : ∀ i, V →L[ℂ] H i) {K : I → Finset E → Type s}
    [∀ i S, NormedAddCommGroup (K i S)] [∀ i S, InnerProductSpace ℂ (K i S)]
    (N : ∀ i S, StrongDual ℝ a → H i ≃ₗᵢ[ℂ] K i S) (x : StrongDual ℝ a) (v : V)
    {Z : Type t} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {n : ℕ} (e : StrongDual ℝ a ≃L[ℝ] (Fin n → ℝ)) (C : (Fin n → ℂ) ≃L[ℂ] Z) (ν : Z)
    {Y : Finset E → Type q} [∀ S, AddCommGroup (Y S)] [∀ S, Module ℂ (Y S)]
    [∀ S, TopologicalSpace (Y S)] (F : ∀ S, Z → Y S) (L : ∀ S, Y S →L[ℂ] V)
    (D : Finset E → Set (Set Z)) : Prop :=
  (∀ S ∈ parabolics Φ a, LocallyFiniteDivisors (D S) ∧
    IsMeromorphicOn 𝓘(ℂ, Z) (F S) (⋃₀ D S)ᶜ) ∧
  ∀ i, ∀ S ∈ parabolics Φ a, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a),
    let η := ν + C (realSlice 0 (e Λ))
    η ∉ ⋃₀ D S → N i S x (ℓ i (L S (F S η))) = N i S (x + Λ) (ℓ i v)

/-- The value on a vector is specified by the blocks. Compatible meromorphic
chamber values exist on a regular ray, and on every such ray the vector sum
extends analytically to zero with this same value. -/
def IsWeightValue {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : Finset E) (a : Submodule ℝ E)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I : Type*} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (ℓ : ∀ i, V →L[ℂ] H i) (M : ∀ i, H i →L[ℂ] H i)
    (B : ∀ i, Finset E → StrongDual ℝ a → H i →L[ℂ] H i) (v w : V) : Prop :=
  (∀ i, ℓ i w = M i (ℓ i v)) ∧ HasRayValues Φ a ℓ B v ∧
    ∀ ξ ∈ regular Φ a, ∀ c : Finset E → ℝ → V,
      (∀ S ∈ parabolics Φ a, MeromorphicAt (c S) 0) →
      (∀ i, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ S ∈ parabolics Φ a, ℓ i (c S t) = B i S (t • ξ) (ℓ i v)) →
      ∃ g : ℝ → V, AnalyticAt ℝ g 0 ∧ rayAction Φ a ξ c =ᶠ[𝓝[≠] 0] g ∧
        g 0 = w ∧ Tendsto (rayAction Φ a ξ c) (𝓝[≠] 0) (𝓝 w)

set_option maxHeartbeats 800000 in
/-- Twisted action followed by the continued weight on smooth tests. -/
def HasContinuedTraces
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
        ∀ A₀ : Finset E, A₀ ⊆ Φ → (∀ α ∈ A₀, restrictedRoot a α ≠ 0) →
        ∀ r₁ r₂ : E → ℂ → ℂ, (∀ α ∈ A₀, IsOppositePair (r₁ α) (r₂ α)) →
        ∀ {J : I → Finset E → Type s} [∀ i S, NormedAddCommGroup (J i S)]
          [∀ i S, InnerProductSpace ℂ (J i S)]
          (N : ∀ i S, StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] J i S),
          (∀ i, RankOneTransitions (H := ↥(p i).range) Φ a (N i)) →
          (∀ i, ∀ S ∈ parabolics Φ a, ∀ u, AnalyticOnNhd ℝ (fun x => N i S x u) Set.univ) →
        ∀ (x : StrongDual ℝ a) {Z : Type t} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
          {n : ℕ} (e : StrongDual ℝ a ≃L[ℝ] (Fin n → ℝ)) (C : (Fin n → ℂ) ≃L[ℂ] Z) (ν : Z)
          {Y : Finset E → Type q} [∀ S, AddCommGroup (Y S)] [∀ S, Module ℂ (Y S)]
          [∀ S, TopologicalSpace (Y S)] (G₀ : π.Space → ∀ S, Z → Y S)
          (P : ∀ S, Y S →L[ℂ] π.Space) (D : Finset E → Set (Set Z)),
          (∀ v ∈ Langlands.Archimedean.smoothVectors 𝓘(ℝ, R.lieAlgebra) π.action,
            IsMeromorphicShift (I := I) (H := fun i => ↥(p i).range) (K := J)
              Φ a ℓ N x v e C ν (G₀ v) P D) →
          let M := fun i => continuedWeight (H := ↥(p i).range) Φ a A₀ r₁ r₂ (N i) x
          let B₀ := fun i => canonicalBlock (H := ↥(p i).range) a A₀ r₁ r₂ (N i) x 1 1
          ∃ (A : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] (π.Space →L[ℂ] π.Space))
            (L : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] ℂ),
            Continuous A ∧ Continuous L ∧
            (∀ f v, IsWeightValue (I := I) (H := fun i => ↥(p i).range)
              Φ a ℓ M B₀ (U f v) (A f v)) ∧
            (∀ f, IsTraceClass (A f) ∧ L f = operatorTrace (A f) ∧
              HasSum (fun i => weightedBlock (V := ↥(p i).range) (M i)
                (actionOnType _ (ℓ i) (U f))) (L f)) ∧
            (∀ f : T, FiniteDimensional ℂ (A f.val).toLinearMap.range) ∧
            ∀ L' : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] ℂ, Continuous L' →
              (∀ f : T, L' f.val = L f.val) → L' = L

/-- The weighted trace on twists of normalized induction, including singular
base parameters of the chamber system. -/
def ContinuedTraceStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    σ.IsUnitary → IsAdmissibleFinite P.zeroLevi σ →
    HasContinuedTraces.{u,v,w,max v z,r,s,t,q} 𝔸 G X R (P.normalizedInduction σ ν)

end Langlands.Stabilization.Local.WeightedReal
