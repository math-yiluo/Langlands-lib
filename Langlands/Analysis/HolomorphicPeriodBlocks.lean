import Langlands.Algebra.CommutingDimensionPrimary
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Joint generalized eigenspaces for commuting period operators -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι W : Type*} [AddCommGroup W] [Module ℂ W]
variable (T : ι → Module.End ℂ W)

/-- The joint generalized eigenspace for the tuple of eigenvalues `χ`. -/
def periodJointBlock (χ : ι → ℂ) : Submodule ℂ W :=
  ⨅ i, (T i).maxGenEigenspace (χ i)

theorem iSup_periodJointBlock [FiniteDimensional ℂ W]
    (hT : ∀ i j, Commute (T i) (T j)) :
    ⨆ χ, periodJointBlock T χ = ⊤ :=
  Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    T (fun i j _ => hT i j) (fun i => (T i).iSup_maxGenEigenspace_eq_top)

theorem exists_periodJointBlock_decomposition [FiniteDimensional ℂ W]
    (hT : ∀ i j, Commute (T i) (T j)) (v : W) :
    ∃ f : (ι → ℂ) →₀ W,
      (∀ χ, f χ ∈ periodJointBlock T χ) ∧ f.sum (fun _ x => x) = v :=
  (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (by rw [iSup_periodJointBlock T hT]; exact Submodule.mem_top)

variable (χ : ι → ℂ)

private theorem periodJointBlock_le (i : ι) :
    periodJointBlock T χ ≤ (T i).maxGenEigenspace (χ i) :=
  iInf_le _ i

theorem periodJointBlock_eigenvalue_ne_zero {i : ι}
    (hT : Function.Injective (T i)) (hχ : periodJointBlock T χ ≠ ⊥) : χ i ≠ 0 := by
  intro hi
  apply hχ
  refine le_antisymm (fun v hv => ?_) bot_le
  have hv' : v ∈ (T i).maxGenEigenspace 0 := by
    rw [← hi]
    exact periodJointBlock_le T χ i hv
  obtain ⟨k, hk⟩ := ((T i).mem_maxGenEigenspace 0 v).mp hv'
  rw [zero_smul, sub_zero] at hk
  exact (Submodule.mem_bot (R := ℂ)).mpr (hT.iterate k (a₁ := v) (a₂ := 0) (by
    rw [← Module.End.pow_apply, ← Module.End.pow_apply, map_zero]
    exact hk))

private theorem mapsTo_periodJointBlock (hT : ∀ i j, Commute (T i) (T j)) (i : ι) :
    MapsTo (T i) (periodJointBlock T χ) (periodJointBlock T χ) := by
  intro v hv
  exact (Submodule.mem_iInf _).mpr fun j =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (hT j i)
      (χ j) (periodJointBlock_le T χ j hv)

variable (hT : ∀ i j, Commute (T i) (T j))

/-- A period operator restricted to a joint generalized eigenspace. -/
def periodBlockOperator (i : ι) : Module.End ℂ (periodJointBlock T χ) :=
  (T i).restrict (mapsTo_periodJointBlock T χ hT i)

@[simp]
theorem coe_periodBlockOperator_apply (i : ι) (v : periodJointBlock T χ) :
    (periodBlockOperator T χ hT i v : W) = T i v :=
  rfl

private theorem periodBlockOperator_commute (i j : ι) :
    Commute (periodBlockOperator T χ hT i) (periodBlockOperator T χ hT j) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun (hT i j).eq v.val

/-- The scalar-subtracted period operator on a joint block, divided by its eigenvalue. -/
def periodBlockNilpotent (i : ι) : Module.End ℂ (periodJointBlock T χ) :=
  (χ i)⁻¹ • (periodBlockOperator T χ hT i -
    algebraMap ℂ (Module.End ℂ (periodJointBlock T χ)) (χ i))

theorem periodBlockNilpotent_commute (i j : ι) :
    Commute (periodBlockNilpotent T χ hT i) (periodBlockNilpotent T χ hT j) := by
  have h := Langlands.CommutingDimension.commute_shift ℂ
    (periodBlockOperator T χ hT) χ (periodBlockOperator_commute T χ hT) i j
  exact (h.smul_left _).smul_right _

theorem isNilpotent_periodBlockNilpotent [FiniteDimensional ℂ W] (i : ι) :
    IsNilpotent (periodBlockNilpotent T χ hT i) := by
  let D := T i - algebraMap ℂ (Module.End ℂ W) (χ i)
  have hD : MapsTo D (periodJointBlock T χ) (periodJointBlock T χ) := by
    intro v hv
    exact (periodJointBlock T χ).sub_mem
      (mapsTo_periodJointBlock T χ hT i hv) ((periodJointBlock T χ).smul_mem (χ i) hv)
  have hnil := Module.End.isNilpotent_restrict_of_le (hp := hD)
    (periodJointBlock_le T χ i)
    ((T i).isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (χ i))
  have heq : periodBlockOperator T χ hT i -
      algebraMap ℂ (Module.End ℂ (periodJointBlock T χ)) (χ i) = D.restrict hD := by
    ext
    rfl
  rw [periodBlockNilpotent, heq]
  exact hnil.smul _

theorem smul_one_add_periodBlockNilpotent (i : ι) (hi : χ i ≠ 0) :
    χ i • (1 + periodBlockNilpotent T χ hT i) = periodBlockOperator T χ hT i := by
  rw [periodBlockNilpotent, smul_add, smul_inv_smul₀ hi, Algebra.algebraMap_eq_smul_one]
  abel

end Langlands.Analysis
