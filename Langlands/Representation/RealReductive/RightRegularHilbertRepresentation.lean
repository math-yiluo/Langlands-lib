import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.Unitary.CompactIsotypicCompleteness

/-! # The right regular representation on a Hilbert space -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Langlands.Analysis Langlands.Archimedean
open scoped Topology InnerProductSpace

universe v

namespace Langlands.RealReductive

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]

local notation "E" => Lp ℂ 2 μ

/-- The right regular action by continuous linear operators on \(L^2\). -/
def rightRegularL2Action : G →* (E →L[ℂ] E) where
  toFun g := (compactRightTranslateL2 μ g).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun x => LinearMap.congr_fun (map_one (compactRightRegular μ)) x
  map_mul' g h := ContinuousLinearMap.ext fun x =>
    LinearMap.congr_fun (map_mul (compactRightRegular μ) g h) x

@[simp]
theorem rightRegularL2Action_apply (g : G) (f : E) :
    rightRegularL2Action μ g f = compactRightRegular μ g f := rfl

variable [R1Space G] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

theorem isContinuousRepresentation_rightRegularL2Action :
    IsContinuousRepresentation (rightRegularL2Action μ) := by
  let R := rightRegularL2Action μ
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, f⟩
  change Tendsto (fun p : G × E ↦ R p.1 p.2) (𝓝 (g, f)) (𝓝 (R g f))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ho : Continuous (fun k ↦ R k f) := continuous_compactRightRegular_apply μ f
  have ht : Tendsto (fun p : G × E ↦ ‖p.2 - f‖ + ‖R p.1 f - R g f‖)
      (𝓝 (g, f)) (𝓝 0) := by
    have hc : Continuous (fun p : G × E ↦ ‖p.2 - f‖ + ‖R p.1 f - R g f‖) :=
      (continuous_snd.sub continuous_const).norm.add
        ((ho.comp continuous_fst).sub continuous_const).norm
    simpa only [sub_self, norm_zero, add_zero] using hc.tendsto (g, f)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  exact Eventually.of_forall fun p ↦ calc
    _ = ‖R p.1 (p.2 - f) + (R p.1 f - R g f)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖R p.1 (p.2 - f)‖ + ‖R p.1 f - R g f‖ := norm_add_le _ _
    _ = _ := congrArg (· + ‖R p.1 f - R g f‖) (norm_compactRightRegular_apply μ p.1 _)

/-- The right regular action bundled as a Hilbert representation. -/
def rightRegularHilbertRepresentation : HilbertRepresentation.{v, v} G where
  Space := E
  action := rightRegularL2Action μ
  continuous_action := isContinuousRepresentation_rightRegularL2Action μ

/-- The bundled right regular action is unitary. -/
def RightRegularHilbertRepresentationStatement : Prop :=
  (rightRegularHilbertRepresentation μ).IsUnitary

theorem rightRegularHilbertRepresentation_isUnitary :
    RightRegularHilbertRepresentationStatement μ :=
  fun g f q => inner_compactRightRegular μ g f q

end Langlands.RealReductive
