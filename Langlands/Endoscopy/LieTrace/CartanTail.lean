import Langlands.Endoscopy.LieKernel.Analysis

/-! # Logarithmic integrals near the singular set in a regular Cartan -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- The logarithmic weight on the positive part of the small discriminant locus. -/
def logTail (m : ℕ) (R x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ Real.exp (-R) then (1 + |Real.log x|) ^ m else 0

/-- A single exponential rate works for all compact sets and all logarithmic powers. -/
def CartanTailStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ y : Space G, Regular G y → ∃ ε : ℝ, 0 < ε ∧
    ∀ dZ : Measure (Cartan G y), dZ.IsAddHaarMeasure →
    ∀ K : Set (Cartan G y), IsCompact K → ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ R : ℝ, 0 ≤ R →
      let D := fun z : Cartan G y => LocalField.residueNormalizedAbsoluteValue F
        (lieDiscriminant F z.val)
      IntegrableOn (fun z => logTail m R (D z)) K dZ ∧
      (∫ z in K, logTail m R (D z) ∂dZ) ≤ B * Real.exp (-(ε * R))

end Langlands.Endoscopy.LieTrace
