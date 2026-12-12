import Langlands.Analysis.HolomorphicPeriodBlocks
import Langlands.Analysis.HolomorphicSystemPeriods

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
  periodJointBlock (logarithmicSystemBasicPeriod A r) χ

local instance logarithmicSystemJointBlockAddCommGroup (χ : ι → ℂ) :
    AddCommGroup (logarithmicSystemJointBlock A r χ) :=
  Submodule.addCommGroup _

private theorem logarithmicSystemBasicPeriod_commute (i j : ι) :
    Commute (logarithmicSystemBasicPeriod A r i) (logarithmicSystemBasicPeriod A r j) :=
  logarithmicSolutionPeriod_commute A r (Pi.single i 1) (Pi.single j 1)

theorem iSup_logarithmicSystemJointBlock [FiniteDimensional ℂ (logarithmicSystemSolutionSpace A r)] :
    ⨆ χ, logarithmicSystemJointBlock A r χ = ⊤ :=
  iSup_periodJointBlock _ (logarithmicSystemBasicPeriod_commute A r)

theorem exists_logarithmicSystemJointBlock_decomposition
    [FiniteDimensional ℂ (logarithmicSystemSolutionSpace A r)]
    (v : logarithmicSystemSolutionSpace A r) :
    ∃ f : (ι → ℂ) →₀ logarithmicSystemSolutionSpace A r,
      (∀ χ, f χ ∈ logarithmicSystemJointBlock A r χ) ∧ f.sum (fun _ x => x) = v :=
  exists_periodJointBlock_decomposition _ (logarithmicSystemBasicPeriod_commute A r) v

variable (χ : ι → ℂ)

theorem logarithmicSystemJointBlock_eigenvalue_ne_zero
    (hχ : logarithmicSystemJointBlock A r χ ≠ ⊥) (i : ι) : χ i ≠ 0 :=
  periodJointBlock_eigenvalue_ne_zero (logarithmicSystemBasicPeriod A r) χ
    (logarithmicSolutionPeriodEquiv A r (Pi.single i 1)).injective hχ

/-- A basic period restricted to the common generalized eigenspace. -/
def logarithmicSystemBlockPeriod (i : ι) :
    Module.End ℂ (logarithmicSystemJointBlock A r χ) :=
  periodBlockOperator (logarithmicSystemBasicPeriod A r) χ
    (logarithmicSystemBasicPeriod_commute A r) i

/-- The nilpotent part after dividing a period by its eigenvalue on the block. -/
def logarithmicSystemBlockNilpotent (i : ι) :
    Module.End ℂ (logarithmicSystemJointBlock A r χ) :=
  periodBlockNilpotent (logarithmicSystemBasicPeriod A r) χ
    (logarithmicSystemBasicPeriod_commute A r) i

theorem logarithmicSystemBlockNilpotent_commute (i j : ι) :
    Commute (logarithmicSystemBlockNilpotent A r χ i) (logarithmicSystemBlockNilpotent A r χ j) :=
  periodBlockNilpotent_commute _ χ (logarithmicSystemBasicPeriod_commute A r) i j

theorem isNilpotent_logarithmicSystemBlockNilpotent
    [FiniteDimensional ℂ (logarithmicSystemSolutionSpace A r)] (i : ι) :
    IsNilpotent (logarithmicSystemBlockNilpotent A r χ i) :=
  isNilpotent_periodBlockNilpotent _ χ (logarithmicSystemBasicPeriod_commute A r) i

theorem smul_one_add_logarithmicSystemBlockNilpotent (i : ι) (hi : χ i ≠ 0) :
    χ i • (1 + logarithmicSystemBlockNilpotent A r χ i) = logarithmicSystemBlockPeriod A r χ i :=
  smul_one_add_periodBlockNilpotent _ χ (logarithmicSystemBasicPeriod_commute A r) i hi

end Langlands.Analysis
