import Langlands.Stabilization.Local.TwistedRealization

/-! # The two height normalizations on regular twisted orbits -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open _root_.CategoryTheory GroupScheme Endoscopy Endoscopy.SimultaneousTransfer MeasureTheory
open Endoscopy.GeometricTransfer Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj NNReal

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M}

/-- Compare the parabolic data before taking heights. The list in `H` may
repeat a parabolic. Completeness is required only at twist-fixed chambers. -/
structure Aligned (H : Geometry L) (D : ArthurData.{v} L)
    (e : D.V ≃ₗ[ℝ] H.V) (c : ℝ≥0) : Prop where
  inclusion : ∀ i, (H.D.parabolic i).levi ≫ (H.D.parabolic i).incl = L.L.levi ≫ L.L.incl
  compact : L.L.chart.K = D.model.integralPoints
  complete : ∀ a : D.fixed, ∃ i, SubgroupFunctor.range (H.D.parabolic i).incl =
    SubgroupFunctor.range (D.chambers.chart a.val).p
  projection : ∀ h, H.D.project h = e (D.project h)
  positive : 0 < c
  measure : H.dV = c • D.volume.map e

/-- Jacobian for the change from valuation to natural logarithm units,
including the change of additive Haar measure. -/
def volumeFactor (D : ArthurData.{v} L) (c : ℝ≥0) : ℝ :=
  (c : ℝ) * Real.log (LocalField.residueCardinality F : ℝ) ^ Module.finrank ℝ D.V

def TwistedNormalizationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (H : Geometry L) (D : ArthurData.{v} L)
    (e : D.V ≃ₗ[ℝ] H.V) (c : ℝ≥0), Aligned H D e c →
    H.Equi ∧ D.fixed.Nonempty ∧
    (∀ g, Set.range (fun i => -H.D.height i g) =
      Set.range (fun a : D.fixed =>
        Real.log (LocalField.residueCardinality F : ℝ) • e (D.vertex g a))) ∧
    (∀ (h : H.Equi) p f, H.raw h p f = (volumeFactor D c : ℂ) * D.integral p f) ∧
    (volumeFactor D c = 1 → ∀ {t : LocalTriplet X} (C : ComparisonInputs t L)
      (h : H.Equi), H.Compatible h C.invariant ↔ RegularIntegral C D)

end Langlands.Stabilization.Local.Twisted
