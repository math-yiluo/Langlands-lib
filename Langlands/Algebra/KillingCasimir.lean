import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.NoncommRing

/-!
# The Casimir action of a nondegenerate Killing form

The sum of products over Killing-dual bases commutes with the Lie
action. In the adjoint representation it is the identity.
-/

noncomputable section

open Function LieAlgebra Module

namespace Langlands.Algebra

variable {K L M ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [Fintype ι]
  [AddCommGroup M] [Module K M]

attribute [local instance] LieRing.ofAssociativeRing

local notation "B" => killingForm K L

/-- Sum of products of the actions of a basis and its Killing-dual
basis. -/
def killingCasimirAction (ρ : L →ₗ⁅K⁆ End K M) (b : Basis ι K L) : End K M := by
  classical
  let c := (B).dualBasis (IsKilling.killingForm_nondegenerate K L) b
  exact ∑ i, ρ (b i) * ρ (c i)

theorem commute_killingCasimirAction (ρ : L →ₗ⁅K⁆ End K M) (b : Basis ι K L) (x : L) :
    Commute (ρ x) (killingCasimirAction ρ b) := by
  classical
  let : FiniteDimensional K L := b.finiteDimensional_of_finite
  let hB := IsKilling.killingForm_nondegenerate K L
  let c := (B).dualBasis hB b
  let a (i j : ι) := b.coord j ⁅x, b i⁆
  have hd (i : ι) (y : L) : B (c i) y = b.coord i y := by
    change B (((B).dualBasis hB b) i) y = b.coord i y
    rw [LinearMap.BilinForm.dualBasis, Basis.map_apply, Basis.coe_dualBasis,
      LinearMap.BilinForm.apply_toDual_symm_apply]
  have hb (i : ι) : ⁅x, b i⁆ = ∑ j, a i j • b j := (b.sum_repr ⁅x, b i⁆).symm
  have hc (i : ι) : ⁅x, c i⁆ = -(∑ j, a j i • c j) := by
    rw [← Finset.sum_neg_distrib]
    refine (c.sum_repr ⁅x, c i⁆).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have hr : c.repr ⁅x, c i⁆ j = -(a j i) := by
      rw [show c.repr ⁅x, c i⁆ j = B ⁅x, c i⁆ (b j) from
        LinearMap.BilinForm.dualBasis_repr_apply hB b _ _]
      change LieModule.traceForm K L L ⁅x, c i⁆ (b j) = _
      rw [LieModule.traceForm_apply_lie_apply']
      exact congrArg Neg.neg (hd i ⁅x, b j⁆)
    rw [hr, neg_smul]
  have hmul (u v : End K M) : ⁅ρ x, u * v⁆ = ⁅ρ x, u⁆ * v + u * ⁅ρ x, v⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  apply sub_eq_zero.mp
  change ⁅ρ x, ∑ i, ρ (b i) * ρ (c i)⁆ = 0
  simp_rw [lie_sum, hmul, ← ρ.map_lie, hb, hc, map_neg, map_sum, map_smul,
    mul_neg, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp_rw [← sub_eq_add_neg, Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_comm

omit [AddCommGroup M] [Module K M] in
/-- The Killing-form Casimir in the adjoint representation is the identity. -/
theorem killingCasimirAction_ad (b : Basis ι K L) :
    killingCasimirAction (LieAlgebra.ad K L) b = 1 := by
  classical
  let hB := IsKilling.killingForm_nondegenerate K L
  let c := (B).dualBasis hB b
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply hB.1
  intro y
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  change B ((∑ i, (LieAlgebra.ad K L (b i)) * LieAlgebra.ad K L (c i)) x) y = B x y
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LieAlgebra.ad_apply, map_sum,
    LinearMap.sum_apply]
  calc
    (∑ i, B ⁅b i, ⁅c i, x⁆⁆ y) = ∑ i, B (b i) ⁅y, ⁅x, c i⁆⁆ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change LieModule.traceForm K L L ⁅b i, ⁅c i, x⁆⁆ y = _
      rw [LieModule.traceForm_apply_lie_apply, ← lie_skew ⁅c i, x⁆ y,
        ← lie_skew (c i) x, lie_neg, neg_neg]
    _ = ∑ i, c.repr (((LieAlgebra.ad K L y).comp (LieAlgebra.ad K L x)) (c i)) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply]
      exact (LieModule.traceForm_comm K L L (b i) _).trans
        (LinearMap.BilinForm.dualBasis_repr_apply hB b _ _).symm
    _ = B y x := by
      rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace _ c]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    _ = B x y := LieModule.traceForm_comm K L L y x

end Langlands.Algebra
