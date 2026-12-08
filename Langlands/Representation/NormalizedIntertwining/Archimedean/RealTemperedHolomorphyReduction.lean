import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexTemperedHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNormalizedExistence

/-!
# Real tempered holomorphy from adjacent discrete-series swaps

With the normalized cocycle and meromorphic presentations, closed-half-plane
holomorphy of adjacent discrete-series swaps gives closed-cone holomorphy for real
discrete-series families. Strict nonvanishing and injectivity on equal gaps then
give nonvanishing for every permutation. Tempered product presentations and
pointwise refinement give the corresponding result for all real tempered blocks.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

/-- Adjacent swaps of real discrete-series blocks are holomorphic in the closed half-plane
of the inversion difference. -/
def RealDiscreteAdjacentHolomorphy : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks ℝ B),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧
      ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t) →
    ∀ (i j : Fin B.length), i.val + 1 = j.val →
      ∀ s : Fin B.length → ℂ, 0 ≤ (s i - s j).re →
        IsNormalizedHolomorphicAt realParameterSystem a (Equiv.swap i j) δ s

set_option backward.isDefEq.respectTransparency false in
/-- The cocycle and adjacent holomorphy, with existence of meromorphic presentations,
give the full closed-cone result for real discrete-series families. -/
theorem realDiscreteSeriesHolomorphy_of_adjacent
    (hcoc : NormalizedCocycleFor ℝ realParameterSystem)
    (hex : TemperedNormalizedPresentationExistence realParameterSystem)
    (hadj : RealDiscreteAdjacentHolomorphy) :
    TemperedHolomorphyForBlocks ℝ realParameterSystem
      (fun _ b => ∃ t, IsDiscreteSeriesBlock realParameterSystem b t) := by
  intro a N B δ hδ σ s hs
  have htemp (i) : IsTemperedBlock realParameterSystem (δ i) := by
    obtain ⟨t, x, hx, hunit, -⟩ := (hδ i).2
    refine ⟨[x], hx, ?_⟩
    intro y hy
    have h : y = x := List.mem_singleton.mp hy
    subst y
    exact hunit.1
  have hhol : NormalizedHolomorphicOnReorderings realParameterSystem a δ :=
    normalizedHolomorphicOnReorderings_of_adjacent (a := a) (π := δ) htemp
      (fun ρ i j hij => hadj a N (permutedShape B ρ) (permutedBlocks ρ δ)
        (fun k => hδ (ρ⁻¹ k)) i j hij)
      (fun ρ τ ω _ u hP hQ =>
        normalizedHolomorphicAt_mul (B := permutedShape B ρ) (π := permutedBlocks ρ δ)
          (σ := τ) (τ := ω) (s := u) hcoc (realPairEpsilon_differentiable a)
          (fun k => (hδ (ρ⁻¹ k)).1) hP hQ
          (hex a N (permutedShape B ρ) _ (fun k => ⟨(hδ (ρ⁻¹ k)).1, htemp (ρ⁻¹ k)⟩) _))
  refine ⟨hhol 1 σ s hs,
    normalizedValue_ne_zero_of_longest (B := B) (π := δ) (a := a)
      hcoc (fun k => (hδ k).1) hhol ?_ σ s⟩
  intro ρ
  exact normalizedValue_revPerm_ne_zero_of_strict_and_equal
    (B := permutedShape B ρ) (π := permutedBlocks ρ δ) (a := a)
    hcoc (fun k => (hδ (ρ⁻¹ k)).1) (fun (η : Equiv.Perm (Fin B.length)) => hhol (η * ρ))
    (realDiscreteStrictNonvanishing a N (permutedShape B ρ) _ (fun k => hδ (ρ⁻¹ k)))
    (fun (η : Equiv.Perm (Fin B.length)) => normalizedValue_injective_of_equalInversions
      (B := permutedShape B (η * ρ)) (π := permutedBlocks (η * ρ) δ) (a := a)
      hcoc (fun k => ⟨(hδ ((η * ρ)⁻¹ k)).1, htemp ((η * ρ)⁻¹ k)⟩)
      (fun (ξ : Equiv.Perm (Fin B.length)) => hhol (ξ * (η * ρ))))

/-- The real tempered result follows from pointwise refinement and the adjacent
discrete-series input, given the normalized cocycle and unnormalized presentations. -/
theorem realTemperedHolomorphyFor_of_discreteAdjacent
    (hcoc : NormalizedCocycleFor ℝ realParameterSystem)
    (hU : UnnormalizedPresentationExistenceFor ℝ)
    (hadj : RealDiscreteAdjacentHolomorphy)
    (href : RefinedIntertwiningAtPointFor ℝ realParameterSystem) :
    TemperedHolomorphyFor ℝ realParameterSystem :=
  temperedHolomorphyFor_of_refinedIntertwining realParameterSystem
    (fun _ b => ∃ t, IsDiscreteSeriesBlock realParameterSystem b t)
    href real_tempered_discrete_product
    (realDiscreteSeriesHolomorphy_of_adjacent hcoc
      (realTemperedNormalizedPresentationExistence_of_unnormalized hU) hadj)

/-- The archimedean closed-cone theorem follows from the cocycle, refinement, and the
real inputs of unnormalized presentation existence and adjacent discrete-series holomorphy. -/
theorem temperedHolomorphyStatement_of_realDiscreteAdjacent
    (hcoc : NormalizedCocycleStatement)
    (hU : UnnormalizedPresentationExistenceFor ℝ)
    (hadj : RealDiscreteAdjacentHolomorphy)
    (href : RefinedIntertwiningAtPointStatement) :
    TemperedHolomorphyStatement :=
  ⟨realTemperedHolomorphyFor_of_discreteAdjacent hcoc.1 hU hadj href.1,
    complexTemperedHolomorphyFor_of_cocycle_of_refinedIntertwining hcoc.2 href.2⟩

end Langlands.NormalizedIntertwining.Archimedean
