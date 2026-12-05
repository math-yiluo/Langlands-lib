import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! # Pointwise isometry families acting on `Lp`

A family `M : X → (F →L[𝕜] F)` of linear maps that is almost everywhere strongly measurable
and whose members are almost everywhere isometries acts on `Lp F p ν` by
`φ ↦ (x ↦ M x (φ x))`. This is a linear isometry (`isometryFamilyLp`). Composed with
`Lp.compMeasurePreservingₗᵢ`, it gives the operators `φ ↦ (x ↦ M x (φ (f x)))` of induced
representations. -/

noncomputable section

open MeasureTheory

open scoped ENNReal

set_option autoImplicit false

namespace Langlands

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ≥0∞}

theorem aestronglyMeasurable_isometryFamily_apply {M : X → F →L[𝕜] F}
    (hM : AEStronglyMeasurable M ν) {φ : X → F} (hφ : AEStronglyMeasurable φ ν) :
    AEStronglyMeasurable (fun x => M x (φ x)) ν :=
  (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F)).aestronglyMeasurable_comp₂ hM hφ

theorem memLp_isometryFamily_apply {M : X → F →L[𝕜] F} (hM : AEStronglyMeasurable M ν)
    (hiso : ∀ᵐ x ∂ν, ∀ v, ‖M x v‖ = ‖v‖) {φ : X → F} (hφ : MemLp φ p ν) :
    MemLp (fun x => M x (φ x)) p ν :=
  hφ.of_le (aestronglyMeasurable_isometryFamily_apply hM hφ.aestronglyMeasurable)
    (hiso.mono fun _ hx => (hx _).le)

variable [Fact (1 ≤ p)]

/-- The linear isometry of `Lp F p ν` given by a measurable family of pointwise isometries:
`φ ↦ (x ↦ M x (φ x))`. -/
def isometryFamilyLp (M : X → F →L[𝕜] F) (hM : AEStronglyMeasurable M ν)
    (hiso : ∀ᵐ x ∂ν, ∀ v, ‖M x v‖ = ‖v‖) : Lp F p ν →ₗᵢ[𝕜] Lp F p ν where
  toFun φ := (memLp_isometryFamily_apply hM hiso (Lp.memLp φ)).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_add φ ψ] with x hx
    simp only [hx, Pi.add_apply, map_add]
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_smul c φ] with x hx
    simp only [hx, Pi.smul_apply, map_smul]
  norm_map' φ := by
    change ‖(memLp_isometryFamily_apply hM hiso (Lp.memLp φ)).toLp _‖ = ‖φ‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae
      (aestronglyMeasurable_isometryFamily_apply hM (Lp.aestronglyMeasurable φ))
      (Lp.aestronglyMeasurable φ) (hiso.mono fun x hx => hx _)

theorem coeFn_isometryFamilyLp (M : X → F →L[𝕜] F) (hM : AEStronglyMeasurable M ν)
    (hiso : ∀ᵐ x ∂ν, ∀ v, ‖M x v‖ = ‖v‖) (φ : Lp F p ν) :
    isometryFamilyLp M hM hiso φ =ᵐ[ν] fun x => M x (φ x) :=
  MemLp.coeFn_toLp (memLp_isometryFamily_apply hM hiso (Lp.memLp φ))

end Langlands
