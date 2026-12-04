import Langlands.Correspondence.Laumon.FiniteFourierChartAcyclicityReduction
import Langlands.Correspondence.Laumon.AffineLineConstantFamilySpecializationProof

/-!
# Acyclicity of the Fourier kernel on the finite chart

This module proves `FiniteFourierChartAcyclicityStatement` (Laumon 1987, (2.3.2.1)(i)): the
vanishing cycles of the shifted Fourier kernel vanish on the open `A × s̄_a` of the special
fibre of the finite chart at a branch `a`. It applies the implication
`finiteFourierChartAcyclicityReduction` to `affineLineConstantFamilySpecialization`, the
invertibility of specialization for constant families on the affine line over the end trait
(SGA 4½, *Th. finitude*, Lemme 2.15 and Corollaire 2.16).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The vanishing cycles of the shifted Fourier kernel vanish on the affine part `A × s̄_a` of
the special fibre of the finite chart (Laumon 1987, (2.3.2.1)(i)). -/
theorem finiteFourierChartAcyclicity : FiniteFourierChartAcyclicityStatement.{u} :=
  finiteFourierChartAcyclicityReduction affineLineConstantFamilySpecialization

end Langlands.Henniart.Laumon
