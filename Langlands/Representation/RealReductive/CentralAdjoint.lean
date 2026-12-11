import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.Regular

/-!
# The adjoint action of central elements

A central element of `G` commutes with every one-parameter subgroup `t ↦ exp(tX)`, so its
ambient conjugation fixes the initial velocity `X`: it acts trivially on the Lie algebra.
Consequently translation by a central element preserves the Weyl discriminant and the
regular set.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A central element of `G` acts trivially on the Lie algebra: `Ad(z) = 1`. -/
theorem adjoint_eq_one_of_mem_center {z : G} (hz : z ∈ Subgroup.center G) :
    R.adjoint z = 1 := by
  let : NormedRing 𝔸 := moduleNormedRing 𝔸
  let : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
  have : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
  refine LinearEquiv.ext fun X => Subtype.ext ?_
  rw [coe_adjoint_apply]
  change ((R.toUnits z : 𝔸ˣ) : 𝔸) * (X : 𝔸) * (((R.toUnits z)⁻¹ : 𝔸ˣ) : 𝔸) = (X : 𝔸)
  let u : 𝔸ˣ := R.toUnits z
  let f : ℝ → 𝔸 := fun t => ((R.toUnits (R.exp (t • X)) : 𝔸ˣ) : 𝔸)
  have hf : HasDerivAt f (X : 𝔸) 0 := R.hasDerivAt_toUnits_exp_smul X
  have hconj : (fun t => (u : 𝔸) * f t * ((u⁻¹ : 𝔸ˣ) : 𝔸)) = f := by
    funext t
    have hc : z * R.exp (t • X) * z⁻¹ = R.exp (t • X) := by
      rw [(Subgroup.mem_center_iff.mp hz (R.exp (t • X))).symm, mul_inv_cancel_right]
    change ((R.toUnits z : 𝔸ˣ) : 𝔸) * ((R.toUnits (R.exp (t • X)) : 𝔸ˣ) : 𝔸) *
        (((R.toUnits z)⁻¹ : 𝔸ˣ) : 𝔸) = ((R.toUnits (R.exp (t • X)) : 𝔸ˣ) : 𝔸)
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_inv, ← map_mul, hc]
  have hg : HasDerivAt (fun t => (u : 𝔸) * f t * ((u⁻¹ : 𝔸ˣ) : 𝔸))
      ((u : 𝔸) * (X : 𝔸) * ((u⁻¹ : 𝔸ˣ) : 𝔸)) 0 :=
    (hf.const_mul (u : 𝔸)).mul_const _
  rw [hconj] at hg
  exact hg.unique hf

/-- Translation by a central element does not change `Ad`. -/
theorem adjoint_mul_of_mem_center {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    R.adjoint (z * g) = R.adjoint g := by
  rw [map_mul, R.adjoint_eq_one_of_mem_center hz, one_mul]

/-- Translation by a central element does not change the Weyl discriminant. -/
theorem weylDiscriminant_mul_of_mem_center {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    R.weylDiscriminant (z * g) = R.weylDiscriminant g := by
  unfold weylDiscriminant weylDiscriminantCoefficients
  rw [R.adjoint_mul_of_mem_center hz]

/-- An element is regular exactly when its translate by a central element is. -/
theorem isRegular_mul_iff_of_mem_center {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    R.IsRegular (z * g) ↔ R.IsRegular g := by
  unfold IsRegular
  rw [R.weylDiscriminant_mul_of_mem_center hz]

end Langlands.RealReductive.RealReductiveGroup
