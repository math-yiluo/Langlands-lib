import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialBoxAverage
import Langlands.Shimura.Unitary.HarrisBoundarySphereHaar
import Langlands.Shimura.Unitary.UnitaryLastRowSphereCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Shrinking horizontal exponential boxes on the unitary sphere

The last row of the horizontal exponential gives a local section of the
last-row map. Its sphere measure has unit density in the horizontal box
coordinates at the identity.
-/

open Filter Matrix MeasureTheory Metric NormedSpace Set
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped ContDiff ENNReal Matrix.Norms.L2Operator Topology

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

local notation "d" m:max => Fintype.card (UnitaryLastRowIndex m)
local notation "X" m:max => (Fin (d m) → ℝ)
local notation "E" m:max => EuclideanSpace ℂ (Fin (m + 1))
local notation "S" m:max => sphere (0 : E m) 1
local notation "U" k:max => unitaryGroup (Fin k) ℂ
local notation "Mat" k:max => Matrix (Fin k) (Fin k) ℂ

/-- The last row of a matrix in the compact unitary group. -/
def unitaryLastRowSphere {m : ℕ} (g : U (m + 1)) : S m :=
  harrisBoundaryLastRow (⟨Unitary.toUnits g, g.prop⟩ : unitaryCompact ℂ (m + 1))

theorem unitaryLastRowSphere_val {m : ℕ} (g : U (m + 1)) :
    (unitaryLastRowSphere g).val = unitaryLastRowVector m g.val := by
  rw [unitaryLastRowSphere, harrisBoundaryLastRow_val]
  rfl

theorem continuous_unitaryLastRowSphere (m : ℕ) :
    Continuous (unitaryLastRowSphere (m := m)) := by
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
  simpa only [Function.comp_def, unitaryLastRowSphere_val] using
    (unitaryLastRowVector m).continuous.comp (continuous_subtype_val (p := (· ∈ U (m + 1))))

/-- Exponential of the horizontal part of the last-row Lie algebra
coordinates, valued in the compact matrix unitary group. -/
def unitaryLastRowHorizontalExp (m : ℕ) (x : X m) : U (m + 1) :=
  definiteSignatureUnitaryEquiv (m + 1)
    ((isExpLieAlgebra_signatureUnitary (m + 1) (m + 1)).expG (unitaryLastRowHorizontal m x))

@[simp]
theorem unitaryLastRowHorizontalExp_val (m : ℕ) (x : X m) :
    (unitaryLastRowHorizontalExp m x).val =
      exp (unitaryLastRowHorizontal m x : Mat (m + 1)) := rfl

theorem continuous_unitaryLastRowHorizontalExp (m : ℕ) :
    Continuous (unitaryLastRowHorizontalExp m) :=
  (definiteSignatureUnitaryEquiv (m + 1)).continuous.comp
    ((isExpLieAlgebra_signatureUnitary (m + 1) (m + 1)).continuous_expG.comp
      (unitaryLastRowHorizontal m).continuous)

local notation "rowExp" m:max => (unitaryLastRowSphere ∘ unitaryLastRowHorizontalExp m)
local notation "coords" m:max => unitaryLastRowSphereCoordinates m
local notation "ratio" m:max => unitaryLastRowHorizontalRatios m

private def lastRowRatioChart (m : ℕ) : OpenPartialHomeomorph (X m) (X m) :=
  (contDiffAt_unitaryLastRowHorizontalRatios m).toOpenPartialHomeomorph (ratio m)
    (f' := ContinuousLinearEquiv.refl ℝ _) (hasFDerivAt_unitaryLastRowHorizontalRatios m) (by simp)

private theorem lastRowRatioChart_zero_mem_source (m : ℕ) :
    (0 : X m) ∈ (lastRowRatioChart m).source :=
  (contDiffAt_unitaryLastRowHorizontalRatios m).mem_toOpenPartialHomeomorph_source
    (f' := ContinuousLinearEquiv.refl ℝ _) (hasFDerivAt_unitaryLastRowHorizontalRatios m) (by simp)

private theorem ratio_rowExp {m : ℕ} (x : X m) :
    polarSphereRatioCoordinates (coords m) ((rowExp m) x).val = (ratio m) x := by
  rw [Function.comp_apply, unitaryLastRowSphere_val, unitaryLastRowHorizontalExp_val,
    unitaryLastRowHorizontalRatios_apply]

private theorem exists_lastRowSphere_ratio_ball (m : ℕ) :
    ∃ r > 0, ball (0 : X m) r ⊆ (lastRowRatioChart m).source ∧
      ∀ x ∈ ball (0 : X m) r, (rowExp m) x = polarSphereRatioSection (coords m) ((ratio m) x) := by
  have hsource : ∀ᶠ x in 𝓝 (0 : X m), x ∈ (lastRowRatioChart m).source :=
    (lastRowRatioChart m).open_source.mem_nhds (lastRowRatioChart_zero_mem_source m)
  have hsection : ∀ᶠ x in 𝓝 (0 : X m),
      (rowExp m) x = polarSphereRatioSection (coords m) ((ratio m) x) := by
    filter_upwards [eventually_positive_unitaryLastRowHorizontalReal m] with x hx
    rw [← ratio_rowExp x, polarSphereRatioSection_coordinates (coords m)]
    simpa only [Function.comp_apply, unitaryLastRowSphere_val, unitaryLastRowHorizontalExp_val] using hx
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (hsource.and hsection)
  exact ⟨r, hr, fun _ hx => (h _ hx).1, fun x hx => (h x hx).2⟩

/-- Small horizontal boxes map injectively to measurable subsets of the
unit sphere. -/
theorem eventually_unitaryLastRowHorizontalSphereBox (m : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      InjOn (rowExp m) (ball 0 ε) ∧ MeasurableSet (rowExp m '' ball 0 ε) := by
  obtain ⟨r, hr, hsrc, hsection⟩ := exists_lastRowSphere_ratio_ball m
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hsub : ball (0 : X m) ε ⊆ ball 0 r := ball_subset_ball hε.2.le
  have himg := (lastRowRatioChart m).isOpen_image_of_subset_source isOpen_ball (hsub.trans hsrc)
  constructor
  · intro x hx y hy he
    apply (lastRowRatioChart m).injOn (hsrc (hsub hx)) (hsrc (hsub hy))
    change (ratio m) x = (ratio m) y
    simpa only [ratio_rowExp] using congrArg (fun v : S m =>
      polarSphereRatioCoordinates (coords m) v.val) he
  · rw [image_congr (fun x hx => hsection x (hsub hx)), ← image_image]
    exact measurableSet_polarSphereRatioSection_image _ himg.measurableSet

/-- In the horizontal coordinates the normalized mass of the sphere image
of the exponential box tends to one. -/
theorem tendsto_unitaryLastRowHorizontalSphereBoxMass (m : ℕ) :
    Tendsto (fun ε : ℝ =>
      (harrisBoundarySphereMeasure (m + 1)).real (rowExp m '' ball 0 ε) / (2 * ε) ^ d m)
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨r, hr, hsrc, hsection⟩ := exists_lastRowSphere_ratio_ball m
  obtain ⟨f', u, hu, hfu, hdu⟩ := contDiffAt_one_iff.mp
    (contDiffAt_unitaryLastRowHorizontalRatios m)
  obtain ⟨s, hs, hsu⟩ := Metric.mem_nhds_iff.mp hu
  let w (y : X m) := (polarSphereRatioRadius (coords m) y) ^ (d m + 1)
  let ρ (x : X m) := |(f' x).det| * w ((ratio m) x)
  have hw : Continuous w := by
    have h : Continuous (fun y : X m => ‖(coords m).symm (1, y)‖) :=
      continuous_norm.comp ((coords m).symm.continuous.comp (continuous_const.prodMk continuous_id))
    have hne (y : X m) : ‖(coords m).symm (1, y)‖ ≠ 0 := by
      intro hy
      exact (polarSphereRatioRadius_pos (coords m) y).ne' (by simp [polarSphereRatioRadius, hy])
    exact (h.inv₀ hne).pow _
  have hρ : ContinuousOn ρ (ball 0 s) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn (hfu.mono hsu)).abs).mul
      (hw.comp_continuousOn fun x hx => (hdu x (hsu hx)).continuousAt.continuousWithinAt)
  have hρ₀ : ρ 0 = 1 := by
    have hd := (hdu 0 (mem_of_mem_nhds hu)).unique (hasFDerivAt_unitaryLastRowHorizontalRatios m)
    have hid : (ContinuousLinearMap.id ℝ (X m)).det = 1 := LinearMap.det_id
    simp [ρ, w, hd, hid]
  have havg := tendsto_average_ball_zero_fin (d m) hs hρ
  rw [hρ₀] at havg
  refine havg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hs)] with ε hε
  have hεr : ball (0 : X m) ε ⊆ ball 0 r :=
    ball_subset_ball (hε.2.trans_le (min_le_left r s)).le
  have hεs : ball (0 : X m) ε ⊆ ball 0 s :=
    ball_subset_ball (hε.2.trans_le (min_le_right r s)).le
  have hεsrc := hεr.trans hsrc
  have himg := (lastRowRatioChart m).isOpen_image_of_subset_source isOpen_ball hεsrc
  change IsOpen ((ratio m) '' ball (0 : X m) ε) at himg
  have hder : ∀ x ∈ ball (0 : X m) ε, HasFDerivWithinAt (ratio m) (f' x) (ball 0 ε) x :=
    fun x hx => (hdu x (hsu (hεs hx))).hasFDerivWithinAt
  congr 1
  rw [image_congr (fun x hx => hsection x (hεr hx)), ← image_image, measureReal_def,
    harrisBoundarySphereMeasure_eq_volume_toSphere,
    polarSphereRatioSection_volume _ (measurePreserving_unitaryLastRowSphereCoordinates m)
      himg.measurableSet,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball hder
      ((lastRowRatioChart m).injOn.mono hεsrc),
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (by
        exact pow_nonneg (polarSphereRatioRadius_pos (coords m) _).le _))
      ((hρ.mono hεs).aestronglyMeasurable measurableSet_ball)]
  simp only [w, ENNReal.ofReal_mul (abs_nonneg _)]

end

end Langlands.Shimura
