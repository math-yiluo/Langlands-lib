import Langlands.Representation.RealReductive.CasimirMultiplier

/-! # Invariance of the quadratic expression for a Casimir form -/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The basis expression for the quadratic element is unchanged under a form isometry.
The linear map to the target algebra need not preserve any bracket. -/
theorem RealReductiveGroup.CasimirForm.IsAdaptedBasis.quadratic_invariant
    {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (hY : B.IsAdaptedBasis Y s) (D : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra)
    (hD : ∀ X Z, B.form (D X) (D Z) = B.form X Z)
    {T : Type*} [Ring T] [Algebra ℝ T] (Q : R.lieAlgebra →ₗ[ℝ] T) :
    ∑ i, s i • (Q (D (Y i)) * Q (D (Y i))) = ∑ i, s i • (Q (Y i) * Q (Y i)) := by
  classical
  have hExpand (X : R.lieAlgebra) : ∑ j, (s j * B.form (Y j) X) • Y j = X := by
    have hCoeff (j : Fin N) : B.form (Y j) X = Y.repr X j * s j := by
      conv_lhs => rw [← Y.sum_repr X]
      simp only [map_sum, map_smul, smul_eq_mul, hY.1, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have he (j : Fin N) : s j * B.form (Y j) X = Y.repr X j := by
      rw [hCoeff, mul_left_comm, hY.2, mul_one]
    simpa only [he] using Y.sum_repr X
  have hCollapse (j : Fin N) :
      ∑ i, (s i * B.form (Y j) (D (Y i))) • Q (D (Y i)) = Q (Y j) := by
    have hSwap (i : Fin N) : B.form (Y j) (D (Y i)) = B.form (Y i) (D.symm (Y j)) := by
      rw [← D.apply_symm_apply (Y j), hD, D.symm_apply_apply]
      exact B.isSymm.eq _ _
    simp_rw [hSwap, ← map_smul Q, ← map_smul D, ← map_sum, hExpand, D.apply_symm_apply]
  calc
    ∑ i, s i • (Q (D (Y i)) * Q (D (Y i))) =
        ∑ i, ∑ j, (s j • ((s i * B.form (Y j) (D (Y i))) • Q (D (Y i)))) * Q (Y j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      nth_rw 2 [← hExpand (D (Y i))]
      rw [map_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, mul_smul_comm, smul_smul, smul_mul_assoc, smul_mul_assoc, smul_smul]
      congr 1
      ring
    _ = ∑ j, s j • (Q (Y j) * Q (Y j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.smul_sum, hCollapse, smul_mul_assoc]

end Langlands.RealReductive
