import Langlands.Stabilization.Local.Weighted.Correction
import Langlands.Endoscopy.Weighted.LogGerm
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart

/-! # Rational characters near the identity of a split torus -/

noncomputable section
open Classical Filter Topology Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm
open Langlands.HarmonicAnalysis.UnitConjugation Langlands.LocalGalois

namespace Langlands.Stabilization.Local.Weighted

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- Coordinates `x ↦ exp(x) - 1` near zero in `F`. -/
def scalarExpChart : OpenPartialHomeomorph F F :=
  letI := localNormedField F
  letI := localNormedField_ultrametric F
  letI := localNormedField_complete F
  (exponentialChart (F := F) (A := F) Set.univ isOpen_univ (Set.mem_univ _)).choose

variable {I : Type} [Fintype I]

/-- Pair a rational character with the logarithm of a torus point. -/
def logPairing (χ : I → ℚ) (t : Torus F I) : F :=
  ∑ i, (χ i : F) * (scalarExpChart F).symm ((t i : F) - 1)

/-- The MW representative of a rational character germ. -/
def rationalEval (χ : I → ℚ) (t : Torus F I) : F :=
  NormedSpace.exp (logPairing F χ t)

/-- Residue-normalized root base of the rational character. -/
def rationalBase (χ : I → ℚ) (t : Torus F I) : ℝ :=
  rootBase (residueNormalizedAbsoluteValue F) (rationalEval F χ t)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The product on a positive set of scaled roots with rational restrictions. -/
def rationalCorrection (a : Submodule ℝ E) (ρ : a → a) (χ : a → I → ℚ)
    (t : Torus F I) : Finset E → StrongDual ℝ a → ℂ :=
  correctionFamily a ρ (fun α => rationalBase F (χ α) t)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.rationalEval
#check Langlands.Stabilization.Local.Weighted.rationalCorrection
