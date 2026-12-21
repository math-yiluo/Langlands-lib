import Langlands.Stabilization.Local.Weighted.Correction
import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.Endoscopy.Weighted.LogGerm

/-! # Correction coefficients at zero and the regular comparison at the identity -/

noncomputable section
open Classical Filter Topology Langlands.GMFamily Langlands.LocalField
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E)

/-- Evaluate the root product for a Levi with split component `L` by the regular limit
of the weighted chamber sum. The input `c` is the chamber formula on positive sets. -/
def leviCorrection (L : Submodule ℝ E) (c : Finset E → StrongDual ℝ a → ℂ) : ℂ :=
  familyZeroValue (R.filter fun β => restrictedRoot L β = 0) a c

/-- The prime coefficient `c'_Q` of a comparison family at spectral parameter zero. -/
def comparisonPrime (c : Finset E → StrongDual ℝ a → ℂ) (Q : Finset E) : ℂ :=
  limUnder (𝓝[primeRegular R a Q] 0) (dPrime R a c Q)

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]

/-- The root bases in a basis of split characters, with residue-normalized absolute value. -/
def perturbationBase (χ : a → I → ℤ) (t : Torus F I) (α : a) : ℝ :=
  rootBase (residueNormalizedAbsoluteValue F) (eval (χ α) t : F)

/-- The directions where none of the nonzero restricted root bases vanishes. -/
def offRootWalls (χ : a → I → ℤ) : Set (Torus F I) :=
  {t | ∀ α ∈ (restrictedRoots a R).erase 0, perturbationBase a F χ t α ≠ 0}

/-- The residual factor `|n|_F` for `δ = nα`, `α` indivisible. -/
def multiplicityBase (indiv : Finset a) (δ : a) : ℝ :=
  if h : ∃ n : ℕ, 0 < n ∧ ∃ α ∈ indiv, δ = n • α then
    residueNormalizedAbsoluteValue F (h.choose : F)
  else 1

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.leviCorrection
#check Langlands.Stabilization.Local.Weighted.comparisonPrime
#check Langlands.Stabilization.Local.Weighted.perturbationBase
#check Langlands.Stabilization.Local.Weighted.offRootWalls
#check Langlands.Stabilization.Local.Weighted.multiplicityBase
