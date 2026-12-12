import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairWeightedSwap

/-! # The real upper lattice swap beyond the weighted strip -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private upperEndpoint from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The upper real lattice singleton swap when the largest cross-segment
distance is at least the weighted strip width. -/
def RealRankTwoUpperSingletonOutsideWeightedStrip : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    (∃ i, n i = 1) → 0 < k 0 → k 1 = 0 → ¬ RealCenteredPairOffLattice k x t →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    (g = 0 ∨ g = 1 / 2) → 1 + |t 0 - t 1| ≤ (k 0 : ℝ) + g →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Bijective T.1

set_option maxHeartbeats 2400000 in
theorem realRankTwoLatticeUpperSingletonSwap_of_outsideWeightedStrip
    (hOutside : RealRankTwoUpperSingletonOutsideWeightedStrip) : RealRankTwoLatticeUpperSingletonSwap := by
  intro n k δ J x t hδ hJ hTwo hk₀ hk₁ hLat hgap
  let g := upperEndpoint k x 1 - upperEndpoint k x 0
  have hg : 0 ≤ g := by
    rcases hgap with h | h <;> change g = _ at h <;> linarith
  by_cases h : (k 0 : ℝ) + g < 1 + |t 0 - t 1|
  · exact realCenteredPairWeightedSwap n k δ J x t hδ hJ
      (realCenteredPairWeightedBound_of_upper hk₁ (sub_nonneg.mp hg) h)
  · exact hOutside n k δ J x t hδ hJ hTwo hk₀ hk₁ hLat hgap (le_of_not_gt h)

/-- The point assertions of Mœglin–Waldspurger I.8 (ii) follow from the
upper real lattice singleton swap beyond the weighted strip. -/
def RealLatticeUpperWeightedReductionStatement : Prop :=
  RealRankTwoUpperSingletonOutsideWeightedStrip → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realLatticeUpperWeightedReduction : RealLatticeUpperWeightedReductionStatement :=
  fun hOutside => realLatticeUpperSingletonReduction
    (realRankTwoLatticeUpperSingletonSwap_of_outsideWeightedStrip hOutside)

end Langlands.NormalizedIntertwining.Archimedean
