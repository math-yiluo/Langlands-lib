import Langlands.Stabilization.Local.WeightedReal.ContinuedTrace
import Langlands.Stabilization.Local.WeightedReal.FaceDescent

/-! # Operator descent from meromorphic shifts on the fine parameter space -/

noncomputable section

open Filter MeasureTheory Langlands Langlands.Analysis Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace
open Langlands.Endoscopy Langlands.RealReductive Langlands.GMFamily
open Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight Classical
open scoped Topology ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z r s t q m

set_option maxHeartbeats 1400000 in
/-- Simultaneous smooth traces for the faces and operator descent for the
coarser parameter using shifts only on the fine parameter space. -/
def ContinuedDescentStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) : Prop :=
    ∀ (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,z} G),
    IsAdmissibleLC π.action R.maximalCompact → (∃ c, HasKTypeMultiplicityBound R π c) →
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
    let U := fun f => (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action
      π.continuous_action μ f).comp (τ.op δ)
    ∃ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
      letI := ss
      let I := KFiniteDual.Block ρ
      let p := fun i : I => KFiniteDual.proj i
      ∃ hp : IsBlockFamily ρ p,
        letI := hp.fin
        ∃ ℓ : ∀ i, π.Space →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) ∧
        (∀ T : π.Space →L[ℂ] π.Space, IsTraceClass T →
          HasSum (fun i => LinearMap.trace ℂ (p i).range (actionOnType _ (ℓ i) T).toLinearMap)
            (operatorTrace T)) ∧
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
          ∀ (b : Submodule ℝ E), IsLeviSpace Φ b → b ≤ a →
          ∀ {D : I → Finset E → Type m} [∀ i S, NormedAddCommGroup (D i S)]
            [∀ i S, InnerProductSpace ℂ (D i S)]
            (M : ∀ i S, StrongDual ℝ b → (p i).range ≃ₗᵢ[ℂ] D i S),
            (∀ i, ∀ Q ∈ parabolics Φ b, ∀ S ∈ parabolics Φ a, Q ⊆ S →
              ∃ t : J i S ≃ₗᵢ[ℂ] D i Q, ∀ Λ, (N i S (x + extendParam b a Λ)).trans t = M i Q Λ) →
          ∀ ξ ∈ a ⊓ bᗮ, CentreReduction.IsGenericOffset Φ b (centralSpace Φ) a ξ →
          let d := dDescent b (centralSpace Φ) a
          let q := descentSection Φ b (centralSpace Φ) ξ
          let V := fun L i => leviBlockWeight (H := ↥(p i).range) Φ a A₀ r₁ r₂ (N i) x (q L)
          let W := fun i => continuedWeight (H := ↥(p i).range) Φ b (stageRoots b A₀)
            (stageFactor a x r₁) (stageFactor a x r₂) (M i) 0
          let B₀ := fun L i => canonicalBlock (H := ↥(p i).range) (K := fun S => J i (q L ∪ S))
            a (A₀ ∩ leviRoots Φ (q L)) r₁ r₂ (fun S => N i (q L ∪ S)) x 1 1
          ∃ (A : Submodule ℝ E → ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ]
              (π.Space →L[ℂ] π.Space))
            (J₀ : Submodule ℝ E → ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G →ₗ[ℂ] ℂ),
            (∀ L ∈ leviSpaces Φ a, Continuous (A L) ∧ Continuous (J₀ L) ∧
              (∀ f v, IsWeightValue (I := I) (H := fun i => ↥(p i).range)
                (leviRoots Φ (q L)) a ℓ (V L) (B₀ L) (U f v) (A L f v)) ∧
              ∀ f, IsTraceClass (A L f) ∧ J₀ L f = operatorTrace (A L f) ∧
                HasSum (fun i => weightedBlock (V := ↥(p i).range) (V L i)
                  (actionOnType _ (ℓ i) (U f))) (J₀ L f)) ∧
            let T := ∑ L ∈ leviSpaces Φ a, (d L : ℂ) • A L
            let J' := ∑ L ∈ leviSpaces Φ a, (d L : ℂ) • J₀ L
            Continuous T ∧ Continuous J' ∧ ∀ f,
              (∀ v i, ℓ i (T f v) = W i (ℓ i (U f v))) ∧
              IsTraceClass (T f) ∧ J' f = operatorTrace (T f) ∧
              HasSum (fun i => weightedBlock (V := ↥(p i).range) (W i)
                (actionOnType _ (ℓ i) (U f))) (J' f) ∧
              ∀ B : π.Space →L[ℂ] π.Space, (∀ v i, ℓ i (B v) = W i (ℓ i (U f v))) → B = T f

end Langlands.Stabilization.Local.WeightedReal
