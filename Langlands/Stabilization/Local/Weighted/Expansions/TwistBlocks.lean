import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Fixed summands in a twisted character -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open BaseChange MeasureTheory HarmonicAnalysis
open scoped Classical

universe u v w z

/-- A finite decomposition into admissible summands permuted by the twist.
The summands may themselves be reducible. -/
structure TwistBlocks {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : V ≃ₗ[ℂ] V) where
  I : Type z
  [finite : Fintype I]
  W : I → Type w
  [add : ∀ i, AddCommGroup (W i)]
  [module : ∀ i, Module ℂ (W i)]
  rep : ∀ i, Representation ℂ G (W i)
  adm : ∀ i, IsAdmissible (rep i)
  inc : ∀ i, (rep i).IntertwiningMap π
  proj : ∀ i, π.IntertwiningMap (rep i)
  retract : ∀ i v, proj i (inc i v) = v
  orthogonal : ∀ i j, i ≠ j → ∀ v, proj i (inc j v) = 0
  total : ∀ v, ∑ i, inc i (proj i v) = v
  perm : Equiv.Perm I
  moves : ∀ i v, ∃ w, U (inc i v) = inc (perm i) w

attribute [instance] TwistBlocks.finite TwistBlocks.add TwistBlocks.module

namespace TwistBlocks

variable {G : Type u} [Group G] [TopologicalSpace G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V} {U : V ≃ₗ[ℂ] V} (B : TwistBlocks.{u,v,w,z} π U)

def fixed : Finset B.I := Finset.univ.filter fun i => B.perm i = i

def diagonal (i : B.I) : Module.End ℂ (B.W i) :=
  (B.proj i).toLinearMap.comp (U.toLinearMap.comp (B.inc i).toLinearMap)

end TwistBlocks

/-- The fixed summands carry twisted actions, their integrated characters
add to the original character, and repeated copies give the multiplicity. -/
def TwistBlocksStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    (hπ : IsAdmissible π) (θ : G ≃* G) (U : V ≃ₗ[ℂ] V),
    (∀ g v, U (π g v) = π (θ g) (U v)) → ∀ B : TwistBlocks.{u,v,w,z} π U,
    (∀ i ∈ B.fixed, Function.Bijective (B.diagonal i) ∧
      ∀ g v, B.diagonal i (B.rep i g v) = B.rep i (θ g) (B.diagonal i v)) ∧
    twistedDistribution μ π hπ U.toLinearMap =
      ∑ i ∈ B.fixed, twistedDistribution μ (B.rep i) (B.adm i) (B.diagonal i) ∧
    ∀ δ : Distribution G,
      (∀ i ∈ B.fixed, twistedDistribution μ (B.rep i) (B.adm i) (B.diagonal i) = δ) →
      twistedDistribution μ π hπ U.toLinearMap = (B.fixed.card : ℂ) • δ

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TwistBlocksStatement
