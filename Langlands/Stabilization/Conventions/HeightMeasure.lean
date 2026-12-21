import Langlands.TraceFormula.TwistedDiscrete.NormalizedSlice

/-! # Haar measures in the translated height decomposition -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Conventions

open Global GroupScheme TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u

/-- The relative normalization on the zero fibre is the ambient Haar scalar
    divided by the scalar on the lifted fixed heights. -/
def HeightMeasureStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (B : Datum hG A) (S : Slice B)
    (μG : Measure (AdelicGroupPoints F G)) [μG.IsHaarMeasure]
    (νA : Measure A) [νA.IsAddHaarMeasure],
    let a := Measure.haarScalarFactor μG Measure.haar
    let b := Measure.addHaarScalarFactor νA volume
    0 < a ∧ 0 < b ∧
    νA.map B.lift = b • (volume : Measure A).map B.lift ∧
    μG.map (fun g => (g * (B.lift (B.height g))⁻¹, B.height g)) =
      ((a / b) • S.measure).prod νA ∧
    ∀ (σ : Measure (AdelicGroupPoints F G)) [SFinite σ],
      ((∀ᵐ g ∂σ, B.height g = 0) ∧
       MeasurePreserving (fun p : AdelicGroupPoints F G × AdelicGroupPoints F G => p.1 * p.2)
         (σ.prod (νA.map B.lift)) μG) ↔ σ = (a / b) • S.measure

end Langlands.Stabilization.Conventions
