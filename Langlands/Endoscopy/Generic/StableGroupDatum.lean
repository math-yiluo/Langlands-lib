import Langlands.Endoscopy.Generic.ChartLinear
import Langlands.Endoscopy.Generic.StableRayRows
import Langlands.Endoscopy.Tempered.NormProductStatement

/-! # Stable group rows on the auxiliary group of a principal comparison -/

namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered Tempered.DirectProduct Tempered.ChartRows LieKernel Filter TraceFormula
open MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology
universe r

set_option maxHeartbeats 1100000 in
/-- The geometric stable classes over the strong index admit normalized
ordinary rows. Any normalized choice acts linearly on projected chart tests
once the fixed supports have contracted into the chart. -/
def StableGroupDatumStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (Λ : Geometry F),
    let G := Λ.target
    let N := fun i : Λ.index => fun y : G => y ∈ groupClass Λ.J i.val
    (∀ i y, Λ.Stable i.val y ↔ N i y) ∧
    (∀ i y, N i y → IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) y)) ∧
    ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant],
      (∃ T : TwistedTransferDatum.{0,0,0} G (MonoidHom.id G) Λ.index,
        T.factor = (fun _ _ => 1) ∧ IsClassSystem (MonoidHom.id G) N T.rep ∧ T.IsNormalized dg) ∧
      ∀ T : TwistedTransferDatum.{0,0,r} G (MonoidHom.id G) Λ.index,
        IsClassSystem (MonoidHom.id G) N T.rep → T.IsNormalized dg →
        (∃ B : Λ.index → Distribution G, ∀ i φ, B i φ = ordinarySum T i φ) ∧
        ∀ (e : OpenPartialHomeomorph (Space Λ.J) G) (π : Module.End ℂ (SchwartzBruhat G))
          (d : ℕ) (t : ℕ → Fˣ),
          0 ∈ e.source → Tendsto (fun l => (t l : F)) atTop (𝓝 0) →
          EventuallyLinear (fun l i φ => ordinarySum T i
            (π (chartTransport e (regularDilation d (t l) φ))))

end Langlands.Endoscopy.Generic
