import Langlands.Endoscopy.Classification.OutsideLevels

/-! # Symmetry of the normalized parabolic constant term -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis
universe g

/-- An involution of the ambient group respects the two integration subgroups
and induces the specified map on the Levi in inducing coordinates. -/
def ParabolicModel.Coordinates.Symmetry {L : LocalGroup.{g}}
    {Y : Type g} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [NonarchimedeanGroup L.X]
    {P : ParabolicModel L.X Y} {dy : Measure Y} (C : P.Coordinates dy)
    (σ : L.X ≃ₜ* L.X) (s : Y → Y) : Prop :=
  Function.Involutive σ ∧ (∀ u ∈ C.chart.U, σ u ∈ C.chart.U) ∧
    (∀ k ∈ C.chart.K, σ k ∈ C.chart.K) ∧
    ∀ y, σ (C.e.symm y).val = (C.e.symm (s y)).val

/-- Descent is equivariant, including on every normalized test at a level
preserved by the involution. The action on the Levi may fix the whole GL
factor and act by a reflection on the residual factor. -/
def OutsideSymmetryStatement : Prop :=
  ∀ {L : LocalGroup.{g}} {Y : Type g} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [NonarchimedeanGroup L.X] [SecondCountableTopology L.X]
    {P : ParabolicModel L.X Y} {dy : Measure Y} (C : P.Coordinates dy)
    (σ : L.X ≃ₜ* L.X) (s : Y → Y), C.Symmetry σ s →
    (∀ f f' : SchwartzBruhat L.X, (∀ x, f' (σ x) = f x) →
      ∀ y, C.constant f' (s y) = C.constant f y) ∧
    ∀ U : OpenSubgroup L.X, L.OnLevels U σ (fun f => ∀ y, C.constant f.val (s y) = C.constant f.val y)

end Langlands.Endoscopy.Classification
