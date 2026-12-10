import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffConjugation
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffJets

/-!
# The cutoff transform in the trace parameter

The negative trace parameter gives a conjugation-invariant function on the
matrix algebra. On regular positive Cartan elements, its quadratic radial
expression is the angle Laplacian after Vandermonde weighting.
-/

open Function Langlands.Shimura MeasureTheory MeasureTheory.Measure Set
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

/-- Matrix parameters whose negative trace covectors are positive. -/
def unitaryLiePositiveTraceParameters (p : ι → ℕ) : Set A :=
  unitaryLieNegativeTraceCovector ⁻¹' unitaryLiePositiveDualCone p

theorem isOpen_unitaryLiePositiveTraceParameters (p : ι → ℕ) :
    IsOpen (unitaryLiePositiveTraceParameters (n := n) p) :=
  (isOpen_unitaryLiePositiveDualCone p).preimage unitaryLieNegativeTraceCovector.continuous

theorem unitaryLieMatrixConjugation_mem_positiveTraceParameters (g : G) {Y : A}
    (hY : Y ∈ unitaryLiePositiveTraceParameters p) :
    unitaryLieMatrixConjugation g Y ∈ unitaryLiePositiveTraceParameters p := by
  change unitaryLieNegativeTraceCovector (unitaryLieMatrixConjugation g Y) ∈
    unitaryLiePositiveDualCone p
  rw [unitaryLieNegativeTraceCovector_conj]
  exact unitaryLiePositiveDualCone_comp_conjugation g⁻¹ hY

/-- The chamber cutoff transform evaluated at the negative trace covector
of a matrix parameter. -/
def unitaryLieChamberCutoffTraceFunction (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) (φ : ScalarTests) : A → ℂ :=
  unitaryLieChamberCutoffTransform μ w φ ∘ unitaryLieNegativeTraceCovector

theorem unitaryLieChamberCutoffTraceFunction_conj
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (g : G) (Y : A) :
    unitaryLieChamberCutoffTraceFunction μ w φ (unitaryLieMatrixConjugation g Y) =
      unitaryLieChamberCutoffTraceFunction μ w φ Y :=
  unitaryLieChamberCutoffTransform_negativeTrace_conj μ w hw hθ φ Y g

set_option backward.isDefEq.respectTransparency false in
theorem contDiffOn_unitaryLieChamberCutoffTraceFunction
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) :
    ContDiffOn ℝ ∞ (unitaryLieChamberCutoffTraceFunction μ w φ)
      (unitaryLiePositiveTraceParameters p) := by
  have hL : ContDiff ℝ ∞ (unitaryLieNegativeTraceCovector (ι := ι) (n := n)) :=
    (unitaryLieNegativeTraceCovector (ι := ι) (n := n)).contDiff
  exact (contDiffOn_unitaryLieChamberCutoffTransform μ w hw hθ φ).comp
    hL.contDiffOn (fun _ hY => hY)

theorem unitaryAngleLaplacian_weightedCutoffTrace
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (η : Angles) (hη : ∀ i, Injective fun k => η (i, k))
    (hY : torusAngleMap ι n η ∈ unitaryLiePositiveTraceParameters p) :
    let f := unitaryLieChamberCutoffTraceFunction μ w φ
    unitaryAngleLaplacian (fun y => unitaryLieVandermonde y * f (torusAngleMap ι n y)) η =
      unitaryLieVandermonde η * unitaryLieTraceLaplacian p f (torusAngleMap ι n η) :=
  unitaryAngleLaplacian_weightedInvariant
    (unitaryLieChamberCutoffTraceFunction_conj μ w hw hθ φ) η hη
    ((contDiffOn_unitaryLieChamberCutoffTraceFunction μ w hw hθ φ).contDiffAt
      ((isOpen_unitaryLiePositiveTraceParameters p).mem_nhds hY))

end

end Langlands.RealReductive
