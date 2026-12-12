import Langlands.Representation.RealReductive.CartanLengthProduct
import Langlands.Representation.RealReductive.CartanLengthConjugation

/-! # Cartan length under multiplication -/

set_option autoImplicit false

noncomputable section

open Set Langlands.LinearLieGroup Langlands.Shimura NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- Bounded Cartan length cuts out a compact set. -/
theorem isCompact_cartanLength_sublevel (r : ℝ) :
    IsCompact {g : G | R.cartanLength g ≤ r} := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨C, hC, hbound⟩ := R.exists_norm_le_mul_cartanLength_exp
    (ContinuousLinearMap.id ℝ R.pSpace) Function.injective_id
  apply ((isCompact_univ.prod (isCompact_closedBall (0 : R.pSpace) (C * r))).image
    e.continuous).of_isClosed_subset (isClosed_le R.continuous_cartanLength_of_traceForm continuous_const)
  intro g hg
  refine ⟨e.symm g, ⟨mem_univ _, ?_⟩, e.apply_symm_apply g⟩
  have hℓ : R.cartanLength g = R.cartanLength (R.exp ((e.symm g).2 : R.lieAlgebra)) := by
    have h := R.cartanLength_mul_exp_mul (e.symm g).1 1 (e.symm g).2
    rwa [Subgroup.coe_one, mul_one, ← R.cartanMap_apply, ← he, e.apply_symm_apply] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hbound (e.symm g).2).trans (mul_le_mul_of_nonneg_left
    (hℓ ▸ (show R.cartanLength g ≤ r from hg)) hC.le)

end Langlands.RealReductive.RealReductiveGroup
