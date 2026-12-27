import Langlands.Stabilization.Local.WeightedReal.FaceDescent
import Langlands.Stabilization.Local.WeightedReal.FiniteLift

/-! # Descent from compact types to smooth twisted tests -/

noncomputable section

open Filter MeasureTheory Langlands Langlands.Analysis Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive Langlands.GMFamily
open Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight Classical
open scoped Topology ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z t r s q m n

/-- Compact representation of the unweighted actions on the test set `T`,
with the face weight lifted on each type and the corresponding Levi trace. -/
def HasFaceModel {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : Submodule ℂ V} {I : Type z} (p : I → F →ₗ[ℂ] F)
    (M : ∀ i, (p i).range →L[ℂ] (p i).range)
    {T : Type t} (U : T → V →L[ℂ] V) (J : T → ℂ) : Prop :=
  ∃ (Y : Type m) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : SecondCountableTopology Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ)
    (Z : Type n) (_ : NormedAddCommGroup Z) (_ : InnerProductSpace ℂ Z) (_ : CompleteSpace Z)
    (_ : TopologicalSpace.SeparableSpace Z)
    (j : V →L[ℂ] Lp Z 2 μ) (r : Lp Z 2 μ →L[ℂ] V) (D : Submodule ℂ Z) (W : D →ₗ[ℂ] Z),
    r.comp j = 1 ∧ IsClosedWeight D W ∧ (∀ i, ActsFibrewise (p i).range (M i) j D W) ∧
    ∀ f : T, ∃ (A : C(Y × Y, Z →L[ℂ] Z)) (L : Z →L[ℂ] Z),
      continuousOperatorKernel μ A = (j.comp (U f)).comp r ∧
      IsTraceClass L ∧ operatorTrace L = J f ∧
      ∀ x, ∃ h : (∫ k, A (k, k) x ∂μ) ∈ D, W ⟨∫ k, A (k, k) x ∂μ, h⟩ = L x

/-- Descent on all smooth tests from compact models for the contributing
faces, the analytic transition identities and continuity of the Levi forms. -/
def SmoothDescentStatement
    (E : Type t) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [IsTopologicalGroup G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G] (X : Type v) : Prop :=
  ∀ (B : TwistedSpace G X) (χ : G →* ℂ) (π : OmegaRepresentation.{u,v,w} B χ)
    (δ : X) (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) [CompactSpace K],
    IsAdmissibleLC π.ordinary.action K →
    letI := testTopology E G
    let T := compactFiniteTests E (fun (k : K) (g : G) => (k : G)⁻¹ * g)
    let F : Submodule ℂ π.ordinary.Space := kFiniteVectors π.ordinary.toFrechet.linearRepresentation K
    let U := fun f : T => (integratedManifoldTestAction 𝓘(ℝ, E) π.ordinary.action
      π.ordinary.continuous_action μ f.val).comp (π.op δ)
    ∀ (ρ : Representation ℂ K F) {I : Type z} (p : I → F →ₗ[ℂ] F) (hp : IsBlockFamily ρ p),
    letI := hp.fin
    ∀ ℓ : ∀ i, π.ordinary.Space →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) →
    ∀ {H : Type r} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      (R : Finset H) (a : Submodule ℝ H), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset H, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r₁ r₂ : H → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r₁ α) (r₂ α)) →
    ∀ {C : I → Finset H → Type s} [∀ i S, NormedAddCommGroup (C i S)]
      [∀ i S, InnerProductSpace ℂ (C i S)]
      (N : ∀ i S, StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] C i S),
      (∀ i, RankOneTransitions (H := ↥(p i).range) R a (N i)) →
      (∀ i, ∀ S ∈ parabolics R a, ∀ v, AnalyticOnNhd ℝ (fun x => N i S x v) Set.univ) →
    ∀ (x : StrongDual ℝ a) (b : Submodule ℝ H), IsLeviSpace R b → b ≤ a →
    ∀ {D : I → Finset H → Type q} [∀ i Q, NormedAddCommGroup (D i Q)]
      [∀ i Q, InnerProductSpace ℂ (D i Q)]
      (M : ∀ i Q, StrongDual ℝ b → (p i).range ≃ₗᵢ[ℂ] D i Q),
      (∀ i, ∀ Q ∈ parabolics R b, ∀ S ∈ parabolics R a, Q ⊆ S →
        ∃ e : C i S ≃ₗᵢ[ℂ] D i Q, ∀ Λ, (N i S (x + extendParam b a Λ)).trans e = M i Q Λ) →
    ∀ ξ ∈ a ⊓ bᗮ, CentreReduction.IsGenericOffset R b (centralSpace R) a ξ →
    let d := dDescent b (centralSpace R) a
    let q := descentSection R b (centralSpace R) ξ
    let W := fun i => continuedWeight (H := ↥(p i).range) R b (stageRoots b A)
      (stageFactor a x r₁) (stageFactor a x r₂) (M i) 0
    let V := fun L i => leviBlockWeight (H := ↥(p i).range) R a A r₁ r₂ (N i) x (q L)
    let c := fun (f : T) i => weightedBlock (V := ↥(p i).range) (W i) (actionOnType _ (ℓ i) (U f))
    ∀ J : Submodule ℝ H → ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ℂ,
      (∀ L ∈ leviSpaces R a, d L ≠ 0 → Continuous (J L) ∧
        HasFaceModel.{w,z,u,m,n} p (V L) U (fun f : T => J L f.val)) →
      let S := ∑ L ∈ leviSpaces R a, (d L : ℂ) • J L
      Continuous S ∧ (∀ f : T, HasSum (c f) (S f.val)) ∧
        ∀ A : ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ℂ, Continuous A →
          (∀ f : T, HasSum (c f) (A f.val)) → A = S

end Langlands.Stabilization.Local.WeightedReal
