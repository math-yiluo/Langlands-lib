import Langlands.Algebra.CommutingDimensionPrimary
import Langlands.Analysis.HolomorphicSystemPeriods
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Joint generalized eigenspaces of the periods of a logarithmic system -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The restricted solutions of the system pulled back to the logarithmic domain. -/
abbrev logarithmicSystemSolutionSpace
    (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ) :=
  restrictedHolomorphicSystemSolutions (fun i w => A i (coordinateExp w)) (logarithmicDomain r)

local instance logarithmicSystemSolutionAddCommGroup
    (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ) :
    AddCommGroup (logarithmicSystemSolutionSpace A r) :=
  Submodule.addCommGroup _

variable (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ)

/-- The solution action of translation by a period in one coordinate. -/
def logarithmicSystemBasicPeriod (i : ι) : Module.End ℂ (logarithmicSystemSolutionSpace A r) :=
  logarithmicSolutionPeriod A r (Pi.single i 1)

/-- The common generalized eigenspace for the basic periods with eigenvalues `χ`. -/
def logarithmicSystemJointBlock (χ : ι → ℂ) : Submodule ℂ (logarithmicSystemSolutionSpace A r) :=
  ⨅ i, (logarithmicSystemBasicPeriod A r i).maxGenEigenspace (χ i)

local instance logarithmicSystemJointBlockAddCommGroup (χ : ι → ℂ) :
    AddCommGroup (logarithmicSystemJointBlock A r χ) :=
  Submodule.addCommGroup _

private theorem logarithmicSystemBasicPeriod_commute (i j : ι) :
    Commute (logarithmicSystemBasicPeriod A r i) (logarithmicSystemBasicPeriod A r j) :=
  logarithmicSolutionPeriod_commute A r (Pi.single i 1) (Pi.single j 1)

theorem iSup_logarithmicSystemJointBlock [FiniteDimensional ℂ (logarithmicSystemSolutionSpace A r)] :
    ⨆ χ, logarithmicSystemJointBlock A r χ = ⊤ :=
  Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (logarithmicSystemBasicPeriod A r) (fun i j _ => logarithmicSystemBasicPeriod_commute A r i j)
    (fun i => (logarithmicSystemBasicPeriod A r i).iSup_maxGenEigenspace_eq_top)

theorem exists_logarithmicSystemJointBlock_decomposition
    [FiniteDimensional ℂ (logarithmicSystemSolutionSpace A r)]
    (v : logarithmicSystemSolutionSpace A r) :
    ∃ f : (ι → ℂ) →₀ logarithmicSystemSolutionSpace A r,
      (∀ χ, f χ ∈ logarithmicSystemJointBlock A r χ) ∧ f.sum (fun _ x => x) = v :=
  (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (by rw [iSup_logarithmicSystemJointBlock A r]; exact Submodule.mem_top)

variable (χ : ι → ℂ)

private theorem logarithmicSystemJointBlock_le (i : ι) :
    logarithmicSystemJointBlock A r χ ≤ (logarithmicSystemBasicPeriod A r i).maxGenEigenspace (χ i) :=
  iInf_le _ i

theorem logarithmicSystemJointBlock_eigenvalue_ne_zero
    (hχ : logarithmicSystemJointBlock A r χ ≠ ⊥) (i : ι) : χ i ≠ 0 := by
  intro hi
  apply hχ
  refine le_antisymm (fun v hv => ?_) bot_le
  let M := logarithmicSystemBasicPeriod A r i
  have hv' : v ∈ M.maxGenEigenspace 0 := by
    rw [← hi]
    exact logarithmicSystemJointBlock_le A r χ i hv
  obtain ⟨k, hk⟩ := (M.mem_maxGenEigenspace 0 v).mp hv'
  have hk' : (M ^ k) v = 0 := by
    rw [zero_smul, sub_zero] at hk
    exact hk
  have hinj : Function.Injective M := (logarithmicSolutionPeriodEquiv A r (Pi.single i 1)).injective
  exact (Submodule.mem_bot (R := ℂ)).mpr (hinj.iterate k (a₁ := v) (a₂ := 0) (by
    rw [← Module.End.pow_apply, ← Module.End.pow_apply, map_zero]
    exact hk'))

private theorem mapsTo_logarithmicSystemJointBlock (i : ι) :
    MapsTo (logarithmicSystemBasicPeriod A r i)
      (logarithmicSystemJointBlock A r χ) (logarithmicSystemJointBlock A r χ) := by
  intro v hv
  change logarithmicSystemBasicPeriod A r i v ∈ logarithmicSystemJointBlock A r χ
  exact (Submodule.mem_iInf _).mpr fun j =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (logarithmicSystemBasicPeriod_commute A r j i)
      (χ j) (logarithmicSystemJointBlock_le A r χ j hv)

/-- A basic period restricted to the common generalized eigenspace. -/
def logarithmicSystemBlockPeriod (i : ι) :
    Module.End ℂ (logarithmicSystemJointBlock A r χ) :=
  (logarithmicSystemBasicPeriod A r i).restrict (mapsTo_logarithmicSystemJointBlock A r χ i)

private theorem logarithmicSystemBlockPeriod_commute (i j : ι) :
    Commute (logarithmicSystemBlockPeriod A r χ i) (logarithmicSystemBlockPeriod A r χ j) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun (logarithmicSystemBasicPeriod_commute A r i j).eq v.val

/-- The nilpotent part after dividing a period by its eigenvalue on the block. -/
def logarithmicSystemBlockNilpotent (i : ι) :
    Module.End ℂ (logarithmicSystemJointBlock A r χ) :=
  (χ i)⁻¹ • (logarithmicSystemBlockPeriod A r χ i -
    algebraMap ℂ (Module.End ℂ (logarithmicSystemJointBlock A r χ)) (χ i))

theorem logarithmicSystemBlockNilpotent_commute (i j : ι) :
    Commute (logarithmicSystemBlockNilpotent A r χ i) (logarithmicSystemBlockNilpotent A r χ j) := by
  have h := Langlands.CommutingDimension.commute_shift ℂ
    (E := Module.End ℂ (logarithmicSystemJointBlock A r χ)) (logarithmicSystemBlockPeriod A r χ) χ
    (logarithmicSystemBlockPeriod_commute A r χ) i j
  exact (h.smul_left _).smul_right _

theorem isNilpotent_logarithmicSystemBlockNilpotent
    [FiniteDimensional ℂ (logarithmicSystemSolutionSpace A r)] (i : ι) :
    IsNilpotent (logarithmicSystemBlockNilpotent A r χ i) := by
  let M := logarithmicSystemBasicPeriod A r i
  let D := M - algebraMap ℂ (Module.End ℂ (logarithmicSystemSolutionSpace A r)) (χ i)
  have hD : MapsTo D (logarithmicSystemJointBlock A r χ) (logarithmicSystemJointBlock A r χ) := by
    intro v hv
    exact (logarithmicSystemJointBlock A r χ).sub_mem
      (mapsTo_logarithmicSystemJointBlock A r χ i hv)
      ((logarithmicSystemJointBlock A r χ).smul_mem (χ i) hv)
  have hnil := Module.End.isNilpotent_restrict_of_le (hp := hD)
    (logarithmicSystemJointBlock_le A r χ i)
    (M.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (χ i))
  have heq : logarithmicSystemBlockPeriod A r χ i -
      algebraMap ℂ (Module.End ℂ (logarithmicSystemJointBlock A r χ)) (χ i) = D.restrict hD := by
    ext
    rfl
  rw [logarithmicSystemBlockNilpotent, heq]
  exact hnil.smul _

theorem smul_one_add_logarithmicSystemBlockNilpotent (i : ι) (hi : χ i ≠ 0) :
    χ i • (1 + logarithmicSystemBlockNilpotent A r χ i) = logarithmicSystemBlockPeriod A r χ i := by
  rw [logarithmicSystemBlockNilpotent, smul_add, smul_inv_smul₀ hi, Algebra.algebraMap_eq_smul_one]
  abel

end Langlands.Analysis
