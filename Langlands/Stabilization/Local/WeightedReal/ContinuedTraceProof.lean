import Langlands.Stabilization.Local.WeightedReal.ContinuedTrace
import Langlands.Stabilization.Local.WeightedReal.ContinuedWeightProof
import Langlands.Stabilization.Local.WeightedReal.MeromorphicChambersProof
import Langlands.Stabilization.Local.WeightedReal.InducedMultiplicityProof
import Langlands.Stabilization.Local.WeightedReal.KTypeTraceProof
import Langlands.Stabilization.Local.WeightedReal.ClosedBlockWeightProof
import Langlands.Stabilization.Local.WeightedReal.RayWeightProof
import Langlands.Stabilization.Local.WeightedReal.SmoothWeightedTraceProof

/-! # Proof of the twisted trace criterion on the unitary axis -/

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

namespace ContinuedTrace

variable {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ A : Finset E} {a : Submodule ℝ E} {r₁ r₂ : E → ℂ → ℂ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I : Type*} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]

private theorem correction (hA : A ⊆ Φ) (hp : ∀ α ∈ A, IsOppositePair (r₁ α) (r₂ α))
    (x : StrongDual ℝ a) (S : Finset E) (hS : S ∈ parabolics Φ a) :
    AnalyticAt ℝ (canonicalFamily a A r₁ r₂ (fun _ _ _ => 1) x S) 0 := by
  have h : AnalyticChambers Φ a (fun _ _ _ => 1) := fun _ =>
    ⟨IsFamilyGerm.of_analytic (fun _ _ => analyticAt_const)
      (Eventually.of_forall fun _ _ _ _ _ _ _ _ => rfl), fun _ _ => analyticAt_const⟩
  exact ((h.canonical hA hp x).2 S hS).comp (f := fun Λ => (x, Λ))
    (analyticAt_const.prod analyticAt_id)

private theorem rays [CompleteSpace V] [∀ i, InnerProductSpace ℂ (H i)]
    (hΦ : IsRootSet Φ) (ha : IsLeviSpace Φ a) (hA : A ⊆ Φ)
    (hp : ∀ α ∈ A, IsOppositePair (r₁ α) (r₂ α))
    {ℓ : ∀ i, V →L[ℂ] H i} {K : I → Finset E → Type s}
    [∀ i S, NormedAddCommGroup (K i S)] [∀ i S, InnerProductSpace ℂ (K i S)]
    {N : ∀ i S, StrongDual ℝ a → H i ≃ₗᵢ[ℂ] K i S} {x : StrongDual ℝ a} {v : V}
    {Z : Type t} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {n : ℕ} {e : StrongDual ℝ a ≃L[ℝ] (Fin n → ℝ)} {C : (Fin n → ℂ) ≃L[ℂ] Z} {ν : Z}
    {Y : Finset E → Type q} [∀ S, AddCommGroup (Y S)] [∀ S, Module ℂ (Y S)]
    [∀ S, TopologicalSpace (Y S)] {F : ∀ S, Z → Y S} {L : ∀ S, Y S →L[ℂ] V}
    {D : Finset E → Set (Set Z)} (h : IsMeromorphicShift Φ a ℓ N x v e C ν F L D) :
    HasRayValues Φ a ℓ (fun i => canonicalBlock a A r₁ r₂ (N i) x 1 1) v := by
  apply meromorphicChambers Φ a hΦ ha ℓ _ v n e C ν F L
    (canonicalFamily a A r₁ r₂ (fun _ _ _ => 1) x) D
  · exact fun S hS => ⟨(h.1 S hS).1, (h.1 S hS).2, correction hA hp x S hS⟩
  intro i S hS
  filter_upwards [h.2 i S hS] with Λ he
  intro η hη
  have heq := congrArg (N i S x).symm (he hη)
  rw [LinearIsometryEquiv.symm_apply_apply] at heq
  rw [map_smul, heq]
  rfl

private theorem limits [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (hΦ : IsRootSet Φ) (ha : IsLeviSpace Φ a) (hA : A ⊆ Φ)
    (hn : ∀ α ∈ A, restrictedRoot a α ≠ 0) (hp : ∀ α ∈ A, IsOppositePair (r₁ α) (r₂ α))
    {K : I → Finset E → Type s} [∀ i S, NormedAddCommGroup (K i S)]
    [∀ i S, InnerProductSpace ℂ (K i S)] (N : ∀ i S, StrongDual ℝ a → H i ≃ₗᵢ[ℂ] K i S)
    (hN : ∀ i, RankOneTransitions Φ a (N i))
    (han : ∀ i, ∀ S ∈ parabolics Φ a, ∀ u, AnalyticOnNhd ℝ (fun x => N i S x u) Set.univ)
    (x : StrongDual ℝ a) (i : I) :
    Tendsto (weightedSum Φ a (canonicalBlock a A r₁ r₂ (N i) x 1 1))
      (𝓝[regular Φ a] 0) (𝓝 (continuedWeight Φ a A r₁ r₂ (N i) x)) :=
  (continuedWeight_spec Φ a hΦ ha A hA hn r₁ r₂ hp (N i) (hN i) (han i)).2.1 x

private theorem value [∀ i, NormedSpace ℂ (H i)]
    {D : Submodule ℂ V} {W : D →ₗ[ℂ] V} {ℓ : ∀ i, V →L[ℂ] H i} {M : ∀ i, H i →L[ℂ] H i}
    {B : ∀ i, Finset E → StrongDual ℝ a → H i →L[ℂ] H i}
    (graph : ∀ v w : V, (∃ hv : v ∈ D, W ⟨v, hv⟩ = w) ↔ ∀ i, ℓ i w = M i (ℓ i v))
    (hlim : ∀ i, Tendsto (weightedSum Φ a (B i)) (𝓝[regular Φ a] 0) (𝓝 (M i)))
    {v w : V} (h : HasRayValues Φ a ℓ B v) (hw : ∃ hv : v ∈ D, w = W ⟨v, hv⟩) :
    IsWeightValue Φ a ℓ M B v w := by
  obtain ⟨hv, rfl⟩ := hw
  refine ⟨(graph _ _).mp ⟨hv, rfl⟩, h, ?_⟩
  intro ξ hξ c hc hproj
  exact (rayWeight Φ a ξ hξ D W ℓ M B graph hlim v c hc hproj).choose_spec

set_option maxHeartbeats 2400000 in
private theorem traces
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v,z} G) (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hmul : ∃ C, HasKTypeMultiplicityBound R π C) :
    HasContinuedTraces.{u,v,w,z,r,s,t,q} 𝔸 G X R π := by
  intro B χ τ δ μ _
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let := testTopology R.lieAlgebra G
  intro K F ρ T U
  obtain ⟨ss, hp, ℓ, hℓ, ht, _⟩ := kTypeTrace 𝔸 G R π hadm
  let := ss
  let I := KFiniteDual.Block ρ
  let p := fun i : I => KFiniteDual.proj i
  let := hp.fin
  refine ⟨ss, hp, ℓ, hℓ, ?_⟩
  intro E _ _ _ Φ a hΦ ha A₀ hA₀ hn r₁ r₂ hp₀ J _ _ N hN han
    x Z _ _ n e C ν Y _ _ _ G₀ P Δ hvec M B₀
  have hlim := limits (I := I) (H := fun i => ↥(p i).range) (K := J)
    hΦ ha hA₀ hn hp₀ N hN han x
  have hr (v : π.Space) (hv : v ∈ Langlands.Archimedean.smoothVectors
      𝓘(ℝ, R.lieAlgebra) π.action) :
      HasRayValues (I := I) (H := fun i => ↥(p i).range) Φ a ℓ B₀ v :=
    rays (I := I) (H := fun i => ↥(p i).range) (K := J) (N := N) (ℓ := ℓ)
      (x := x) (v := v) (e := e) (C := C) (ν := ν) (Y := Y) (F := G₀ v) (L := P)
      (D := Δ) hΦ ha hA₀ hp₀ (hvec v hv)
  obtain ⟨D, W, hF, hclosed, graph, _, _, hsum⟩ := closedBlockWeight F ρ p hp ℓ hℓ ht M
  have hs : Langlands.Archimedean.smoothVectors 𝓘(ℝ, R.lieAlgebra) π.action ≤ D := by
    intro x hx
    obtain ⟨ξ, hξ, c, hc, hproj⟩ := hr x hx
    exact (rayWeight Φ a ξ hξ D W ℓ M B₀ graph hlim x c hc hproj).choose
  obtain ⟨A, L, hA, hL, hact, htrace, hfin, huniq⟩ :=
    smoothWeightedTrace 𝔸 G X R B χ τ.toOmega δ μ hadm hmul D W hF hs hclosed
  refine ⟨A, L, hA, hL, ?_, ?_, ?_, huniq⟩
  · intro f v
    have hv := isSmoothVector_integratedManifoldTestAction
      𝓘(ℝ, R.lieAlgebra) π.action π.continuous_action μ f (τ.op δ v)
    exact value (I := I) (H := fun i => ↥(p i).range) (Φ := Φ) (a := a) (B := B₀)
      (W := W) (M := M) (ℓ := ℓ) (v := U f v) (w := A f v)
      graph hlim (hr (U f v) hv) (hact f v)
  · intro f
    obtain ⟨hclass, hval⟩ := htrace f
    refine ⟨hclass, hval, ?_⟩
    rw [hval]
    exact hsum (U f) (A f) hclass (hact f)
  · intro f
    obtain ⟨Q, hQ, _, _, hq⟩ := hfin f
    have he : A f.val = Q := by
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨_, h1⟩ := hact f.val x
      obtain ⟨_, h2⟩ := hq x
      exact h1.trans h2.symm
    rw [← he] at hQ
    exact hQ

end ContinuedTrace

/-- The induced multiplicity estimate supplies the smooth trace bound. -/
theorem continuedTrace
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) :
    ContinuedTraceStatement.{u,v,w,z,r,s,t,q} 𝔸 G X := by
  intro R P σ ν hu hσ
  obtain ⟨n, _, hbound⟩ := inducedMultiplicity 𝔸 G R P σ hu hσ
  obtain ⟨hadm, hmul⟩ := hbound ν
  exact ContinuedTrace.traces 𝔸 G X R (P.normalizedInduction σ ν) hadm ⟨n, hmul⟩

end Langlands.Stabilization.Local.WeightedReal
