import Langlands.Representation.RealReductive.InductionBasicStatement
import Langlands.Representation.RealReductive.TemperedInductionDecompositionStatement
import Langlands.Representation.RealReductive.NondegenerateLimitTemperedStatement
import Langlands.Representation.RealReductive.BasicImaginaryTemperedStatement

/-! # Reduction of the imaginary-exponent basic decomposition to unitary induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The positive-twist, tempered-decomposition and trace statement for basic
representations with imaginary exponent (`BasicImaginaryTemperedStatement`) follows,
for every linear real reductive group, from three inputs: unitarity, induction in
stages and the uniform `K`-type bound for normalized induction
(`InductionBasicStatement`); the finite orthogonal tempered decomposition of unitary
induction from tempered data (`TemperedInductionDecompositionStatement`); and
temperedness of unitary nondegenerate limits of discrete series
(`NondegenerateLimitTemperedStatement`). -/
def BasicImaginaryTemperedReductionStatement : Prop :=
  InductionBasicStatement.{u, v, w} →
  TemperedInductionDecompositionStatement.{u, v, w} →
  NondegenerateLimitTemperedStatement.{u, v, w} →
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    BasicImaginaryTemperedStatement.{u, v, w} R

end Langlands.RealReductive
