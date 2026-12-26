import Langlands.Stabilization.Local.WeightedReal.InducedWeightedTrace
import Langlands.Stabilization.Local.WeightedReal.InducedMultiplicityProof
import Langlands.Stabilization.Local.WeightedReal.KTypeTraceProof
import Langlands.Stabilization.Local.WeightedReal.ClosedBlockWeightProof
import Langlands.Stabilization.Local.WeightedReal.RayWeightProof
import Langlands.Stabilization.Local.WeightedReal.RegularWeightProof
import Langlands.Stabilization.Local.WeightedReal.SmoothWeightedTraceProof

/-! # Construction of the regular weighted trace on normalized induction -/

noncomputable section

open Filter MeasureTheory Langlands Langlands.Analysis Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace
open Langlands.Endoscopy Langlands.RealReductive Langlands.GMFamily
open Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
open scoped Topology ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z r s

private theorem regularLimit {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : Finset E) (a : Submodule ℝ E)
    (hΦ : IsRootSet Φ) (ha : IsLeviSpace Φ a)
    (H : Type z) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (Y : Finset E → Type s) [∀ S, NormedAddCommGroup (Y S)] [∀ S, NormedSpace ℂ (Y S)]
    (J : ∀ S, StrongDual ℝ a → H →L[ℂ] Y S) (J' : ∀ S, StrongDual ℝ a → Y S →L[ℂ] H)
    (hreg : RegularWeight.RegularData Φ a J J') :
    Tendsto (weightedSum Φ a (RegularWeight.chamber a J J')) (𝓝[regular Φ a] 0)
      (𝓝 (RegularWeight.weight Φ a J J')) :=
  (regularWeight Φ a hΦ ha J J' hreg).2.2.2.1

set_option maxHeartbeats 800000 in
/-- Regular weighted traces, with their sums over the compact types, for a Hilbert
representation that is admissible for the maximal compact subgroup and has a
compact type multiplicity bound. -/
private theorem regularTraces
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v,z} G) (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hmul : ∃ C, HasKTypeMultiplicityBound R π C) :
    HasRegularWeightedTraces.{u,v,w,z,r,s} 𝔸 G X R π := by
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
  intro E _ _ _ Φ a hΦ ha Y _ _ J J' hreg hvec M
  let C := fun i => RegularWeight.chamber (H := ↥(p i).range) a (J i) (J' i)
  have hlim (i : I) := regularLimit Φ a hΦ ha (p i).range (Y i) (J i) (J' i) (hreg i)
  obtain ⟨D, W, hF, hclosed, graph, _, _, hsum⟩ := closedBlockWeight F ρ p hp ℓ hℓ ht M
  have hs : Langlands.Archimedean.smoothVectors 𝓘(ℝ, R.lieAlgebra) π.action ≤ D := by
    intro x hx
    obtain ⟨ξ, hξ, c, hc, hproj⟩ := hvec x hx
    exact (rayWeight Φ a ξ hξ D W ℓ M C graph hlim x c hc hproj).choose
  obtain ⟨A, L, hA, hL, hact, htrace, hfin, huniq⟩ :=
    smoothWeightedTrace 𝔸 G X R B χ τ.toOmega δ μ hadm hmul D W hF hs hclosed
  refine ⟨A, L, hA, hL, ?_, ?_, ?_, huniq⟩
  · intro f x
    obtain ⟨hx, he⟩ := hact f x
    exact (graph (U f x) (A f x)).mp ⟨hx, he.symm⟩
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

/-- The regular weighted trace formula for all twists of the normalized induction of
unitary admissible finite length data. -/
theorem inducedWeightedTrace
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) :
    InducedWeightedTraceStatement.{u,v,w,z,r,s} 𝔸 G X := by
  intro R P σ ν hu hσ
  obtain ⟨n, _, hbound⟩ := inducedMultiplicity 𝔸 G R P σ hu hσ
  obtain ⟨hadm, hmul⟩ := hbound ν
  exact regularTraces 𝔸 G X R (P.normalizedInduction σ ν) hadm ⟨n, hmul⟩

end Langlands.Stabilization.Local.WeightedReal
