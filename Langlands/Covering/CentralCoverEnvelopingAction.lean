import Langlands.Covering.CentralCoverArchimedeanLocalFactorization
import Langlands.Covering.CentralCoverSliceLocality
import Langlands.Automorphic.GroupSchemeAutomorphicLeftTranslation

/-! # The archimedean enveloping action on smooth covering functions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

section Action

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ}
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

omit [IsTopologicalGroup E] in
/-- Apply an archimedean enveloping operator to a smooth covering function
pointwise, by evaluating its action on a slice at the identity. -/
def coverEnvelopingValue (hφ : IsSmoothFunction π φ)
    (D : AdelicEnvelopingAlgebra F G hsmooth) (e : E) : ℂ :=
  (plotSmoothEnvelopingAction F G hsmooth hcalc D (Classical.choose (hφ.2.1 e))).val 1

omit [IsTopologicalGroup E] in
/-- The value can be computed on any smooth archimedean slice at the given point. -/
theorem coverEnvelopingValue_of_slice (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (D : AdelicEnvelopingAlgebra F G hsmooth)
    {e : E} {h : InfinitePlotSmoothFunctions F G} (hh : IsArchimedeanSlice π φ e h.val) :
    coverEnvelopingValue hcalc hφ D e = (plotSmoothEnvelopingAction F G hsmooth hcalc D h).val 1 :=
  plotSmoothEnvelopingAction_slice_eq hcalc hπ.isCoveringMap (Classical.choose_spec (hφ.2.1 e)) hh D

/-- In the right neighborhood of a point, the enveloping derivative factors
through the infinite projection via the derivative of any slice at that point. -/
theorem coverEnvelopingValue_eventually_apply_infinite (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (D : AdelicEnvelopingAlgebra F G hsmooth)
    {e : E} {h : InfinitePlotSmoothFunctions F G} (hh : IsArchimedeanSlice π φ e h.val) :
    ∀ᶠ y in 𝓝 (1 : E), coverEnvelopingValue hcalc hφ D (e * y) =
      (plotSmoothEnvelopingAction F G hsmooth hcalc D h).val (infinite F G (π y)) := by
  obtain ⟨L, hL, hFixed⟩ := hφ.2.2
  let V := {y : E | φ (e * y) = h.val (infinite F G (π y))}
  have hV : V ∈ 𝓝 (1 : E) := hh.eventually_apply_infinite hπ hL hFixed
  obtain ⟨W, hWV, hWo, hW1⟩ := mem_nhds_iff.mp hV
  filter_upwards [hWo.mem_nhds hW1] with y hy
  have ht : Tendsto (fun z : E => y * z) (𝓝 1) (𝓝 y) :=
    (continuous_const.mul continuous_id).tendsto' 1 y (mul_one y)
  let hySlice := plotSmoothLeftTranslation F G (infinite F G (π y)) h
  have hhySlice : IsArchimedeanSlice π φ (e * y) hySlice.val :=
    IsArchimedeanSlice.of_eventually_apply_infinite (by
      filter_upwards [ht (hWo.mem_nhds hy)] with z hz
      have hyz : φ (e * (y * z)) = h.val (infinite F G (π (y * z))) := hWV hz
      simpa only [hySlice, plotSmoothLeftTranslation_apply, mul_assoc, map_mul] using hyz)
  rw [coverEnvelopingValue_of_slice hcalc hπ hφ D hhySlice]
  simp only [hySlice, plotSmoothEnvelopingAction_leftTranslation hcalc,
    plotSmoothLeftTranslation_apply, mul_one]

/-- Differentiation preserves an arbitrary level that fixes the function. -/
theorem coverEnvelopingValue_rightInvariant (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (D : AdelicEnvelopingAlgebra F G hsmooth)
    {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L) (hFixed : IsRightInvariantUnder L φ) :
    IsRightInvariantUnder L (coverEnvelopingValue hcalc hφ D) := by
  intro y hy e
  obtain ⟨h, hh⟩ := hφ.2.1 e
  have ht : Tendsto (fun z : E => y * z * y⁻¹) (𝓝 1) (𝓝 1) :=
    ((continuous_const.mul continuous_id).mul continuous_const).tendsto' 1 1 (by simp)
  have hhy : IsArchimedeanSlice π φ (e * y) h.val :=
    IsArchimedeanSlice.of_eventually_apply_infinite (by
      filter_upwards [ht (hh.eventually_apply_infinite hπ hL hFixed)] with z hz
      change φ (e * (y * z * y⁻¹)) = h.val (infinite F G (π (y * z * y⁻¹))) at hz
      calc
        φ ((e * y) * z) = φ ((e * (y * z * y⁻¹)) * y) := congrArg φ (by group)
        _ = φ (e * (y * z * y⁻¹)) := hFixed y hy _
        _ = h.val (infinite F G (π z)) := by
          simpa only [map_mul, map_inv, hL.1 y hy, one_mul, inv_one, mul_one] using hz)
  rw [coverEnvelopingValue_of_slice hcalc hπ hφ D hhy,
    coverEnvelopingValue_of_slice hcalc hπ hφ D hh]

/-- Each archimedean enveloping derivative is a smooth covering function. -/
theorem coverEnvelopingValue_smooth (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (D : AdelicEnvelopingAlgebra F G hsmooth) :
    IsSmoothFunction π (coverEnvelopingValue hcalc hφ D) := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  obtain ⟨L, hL, hFixed⟩ := hφ.2.2
  refine ⟨continuous_iff_continuousAt.mpr fun e => ?_, fun e => ?_,
    ⟨L, hL, coverEnvelopingValue_rightInvariant hcalc hπ hφ D hL hFixed⟩⟩
  · obtain ⟨h, hh⟩ := hφ.2.1 e
    let Dh := (plotSmoothEnvelopingAction F G hsmooth hcalc D h)
    have hDh : Continuous Dh.val :=
      ((isPlotSmooth_iff_contMDiff F G hsmooth Dh.val).mp Dh.property).continuous
    have heq : (fun y : E => coverEnvelopingValue hcalc hφ D (e * y)) =ᶠ[𝓝 1]
        fun y => Dh.val (infinite F G (π y)) :=
      coverEnvelopingValue_eventually_apply_infinite hcalc hπ hφ D hh
    have hcont : ContinuousAt (fun y : E => coverEnvelopingValue hcalc hφ D (e * y)) 1 :=
      (hDh.comp ((infinite F G).continuous.comp hπ.isCoveringMap.continuous)).continuousAt.congr
        heq.symm
    have ht : Tendsto (fun z : E => e⁻¹ * z) (𝓝 e) (𝓝 1) :=
      (continuous_const.mul continuous_id).tendsto' e 1 (inv_mul_cancel e)
    simpa only [ContinuousAt, Function.comp_def, mul_inv_cancel_left, mul_one] using
      hcont.tendsto.comp ht
  · obtain ⟨h, hh⟩ := hφ.2.1 e
    exact ⟨plotSmoothEnvelopingAction F G hsmooth hcalc D h,
      IsArchimedeanSlice.of_eventually_apply_infinite
        (coverEnvelopingValue_eventually_apply_infinite hcalc hπ hφ D hh)⟩

omit [IsTopologicalGroup E] in
/-- Archimedean differentiation commutes with left covariance by a scalar. -/
theorem coverEnvelopingValue_left_covariant (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (D : AdelicEnvelopingAlgebra F G hsmooth)
    (b : E) (c : ℂ) (hb : ∀ e, φ (b * e) = c * φ e) (e : E) :
    coverEnvelopingValue hcalc hφ D (b * e) = c * coverEnvelopingValue hcalc hφ D e := by
  obtain ⟨h, hh⟩ := hφ.2.1 e
  have hbh : IsArchimedeanSlice π φ (b * e) (c • h : InfinitePlotSmoothFunctions F G).val := by
    filter_upwards [hh] with y hy x hx
    rw [mul_assoc, hb, hy x hx]
    rfl
  rw [coverEnvelopingValue_of_slice hcalc hπ hφ D hbh,
    coverEnvelopingValue_of_slice hcalc hπ hφ D hh, map_smul]
  rfl

/-- Composition of archimedean derivatives agrees with enveloping multiplication. -/
theorem coverEnvelopingValue_mul (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (D D' : AdelicEnvelopingAlgebra F G hsmooth) :
    coverEnvelopingValue hcalc hφ (D * D') =
      coverEnvelopingValue hcalc (coverEnvelopingValue_smooth hcalc hπ hφ D') D := by
  funext e
  obtain ⟨h, hh⟩ := hφ.2.1 e
  have hDh : IsArchimedeanSlice π (coverEnvelopingValue hcalc hφ D') e
      (plotSmoothEnvelopingAction F G hsmooth hcalc D' h).val :=
    IsArchimedeanSlice.of_eventually_apply_infinite
      (coverEnvelopingValue_eventually_apply_infinite hcalc hπ hφ D' hh)
  rw [coverEnvelopingValue_of_slice hcalc hπ hφ (D * D') hh,
    coverEnvelopingValue_of_slice hcalc hπ (coverEnvelopingValue_smooth hcalc hπ hφ D') D hDh,
    map_mul]
  rfl

/-- Every central ideal that annihilates a smooth covering function also
annihilates its enveloping derivatives. -/
theorem coverEnvelopingValue_centerFinite (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (hZ : IsCenterFinite hsmooth hcalc π φ)
    (D : AdelicEnvelopingAlgebra F G hsmooth) :
    IsCenterFinite hsmooth hcalc π (coverEnvelopingValue hcalc hφ D) := by
  obtain ⟨J, hJ, hAnn⟩ := hZ
  refine ⟨J, hJ, fun z hz e h hh => ?_⟩
  have hD := coverEnvelopingValue_smooth hcalc hπ hφ D
  have hzφ : coverEnvelopingValue hcalc hφ z.val = 0 := by
    funext x
    obtain ⟨h', hh'⟩ := hφ.2.1 x
    rw [coverEnvelopingValue_of_slice hcalc hπ hφ z.val hh']
    exact hAnn z hz x h' hh'
  change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val h).val 1 = 0
  rw [← coverEnvelopingValue_of_slice hcalc hπ hD z.val hh,
    ← coverEnvelopingValue_mul hcalc hπ hφ z.val D,
    ← Subalgebra.mem_center_iff.mp z.property D,
    coverEnvelopingValue_mul hcalc hπ hφ D z.val]
  have hzero : IsArchimedeanSlice π (coverEnvelopingValue hcalc hφ z.val) e
      (0 : InfinitePlotSmoothFunctions F G).val := by
    rw [hzφ]
    exact Filter.Eventually.of_forall fun _ _ _ => rfl
  rw [coverEnvelopingValue_of_slice hcalc hπ (coverEnvelopingValue_smooth hcalc hπ hφ z.val) D hzero,
    map_zero]
  rfl

end Action

/-- The archimedean enveloping derivative preserves smoothness and finite
level on a finite central covering, and has the differentiated local slice. -/
def CoverEnvelopingActionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (φ : E → ℂ)
    (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsFiniteCentralCovering π → ∀ (hφ : IsSmoothFunction π φ)
    (D : AdelicEnvelopingAlgebra F G hsmooth),
    IsSmoothFunction π (coverEnvelopingValue hcalc hφ D) ∧
    (∀ L : Subgroup E, IsFiniteLevelSubgroup π L → IsRightInvariantUnder L φ →
      IsRightInvariantUnder L (coverEnvelopingValue hcalc hφ D)) ∧
    ∀ (e : E) (h : InfinitePlotSmoothFunctions F G), IsArchimedeanSlice π φ e h.val →
      ∀ᶠ y in 𝓝 (1 : E), coverEnvelopingValue hcalc hφ D (e * y) =
        (plotSmoothEnvelopingAction F G hsmooth hcalc D h).val (infinite F G (π y))

theorem coverEnvelopingAction : CoverEnvelopingActionStatement.{u, v} := by
  intro F _ _ G _ E _ _ _ π φ d hsmooth hcalc hπ hφ D
  exact ⟨coverEnvelopingValue_smooth hcalc hπ hφ D,
    fun _ => coverEnvelopingValue_rightInvariant hcalc hπ hφ D,
    fun _ _ => coverEnvelopingValue_eventually_apply_infinite hcalc hπ hφ D⟩

end Langlands.Covering.CentralCover
