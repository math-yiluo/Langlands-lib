import Langlands.TraceFormula.RestrictedTensor.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Taking fixed vectors in a space of square-integrable sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
open MeasureTheory TopologicalSpace

namespace Langlands.Analysis
open Langlands.TraceFormula.RestrictedTensor

variable {U F : Type*} [Group U] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] (σ : U →* F →L[ℂ] F)

local notation "W" => fixedSubspace σ

section Restriction
variable {P : Type*} [Group P] (ρ : P →* F →L[ℂ] F)
  (hc : ∀ p u, ρ p ∘L σ u = σ u ∘L ρ p)

/-- The restriction of a commuting action to the fixed vectors. -/
def fixedFibreAction : P →* W →L[ℂ] W where
  toFun p := ((ρ p).comp (W).subtypeL).codRestrict W fun w u => by
    change σ u (ρ p w.val) = ρ p w.val
    rw [← ContinuousLinearMap.comp_apply, ← hc, ContinuousLinearMap.comp_apply, w.property u]
  map_one' := by
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    change ρ 1 w.val = w.val
    rw [map_one]
    rfl
  map_mul' p q := by
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    change ρ (p * q) w.val = ρ p (ρ q w.val)
    rw [map_mul]
    rfl

theorem fixedFibreAction_intertwine (hn : ∀ p z, ‖ρ p z‖ = ‖z‖) (p : P) (z : F) :
    (W).orthogonalProjectionOnto (ρ p z) =
      fixedFibreAction σ ρ hc p ((W).orthogonalProjectionOnto z) := by
  apply Subtype.ext
  exact (DFunLike.congr_fun (comp_fixedProjection_of_commute (τ := σ) (ρ p) (ρ p⁻¹)
    (inner_act_left hn p) (hc p) (hc p⁻¹)) z).symm

end Restriction

section Sections
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) (H : Submodule ℂ (Lp F 2 ν))

/-- Apply the projection onto the fixed fibre at each point. -/
def fixedFibreProjection : H →L[ℂ] Lp W 2 ν :=
  ((W).orthogonalProjectionOnto.compLpL 2 ν).comp H.subtypeL

theorem fixedFibreProjection_ae (w : H) :
    fixedFibreProjection σ ν H w =ᵐ[ν] fun x => (W).orthogonalProjectionOnto (w.val x) :=
  (W).orthogonalProjectionOnto.coeFn_compLpL w.val

variable [CompleteSpace H] (τ : U →* H →L[ℂ] H)
  (he : ∀ u (w : H), (τ u w).val =ᵐ[ν] fun x => σ u (w.val x))

include he in
/-- Projecting to the fixed fibre absorbs the orthogonal projection onto
invariant sections. No countability of the group is needed for this identity. -/
theorem fixedFibreProjection_fixed (hn : ∀ u z, ‖σ u z‖ = ‖z‖)
    (ht : ∀ u z, ‖τ u z‖ = ‖z‖) (w : H) :
    fixedFibreProjection σ ν H (fixedProjection τ w) = fixedFibreProjection σ ν H w := by
  let J := fixedFibreProjection σ ν H
  have hJ (u : U) (z : H) : J (τ u z) = J z := by
    apply Lp.ext
    filter_upwards [fixedFibreProjection_ae σ ν H (τ u z), he u z,
      fixedFibreProjection_ae σ ν H z] with x hu hx hz
    change fixedFibreProjection σ ν H (τ u z) x = fixedFibreProjection σ ν H z x
    rw [hu, hx, hz]
    exact Subtype.ext (DFunLike.congr_fun (fixedProjection_act hn u) (z.val x))
  have ha (y : Lp W 2 ν) : J.adjoint y ∈ fixedSubspace τ := by
    intro u
    apply ext_inner_right ℂ
    intro z
    rw [inner_act_left ht, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, hJ]
  apply ext_inner_right ℂ
  intro y
  change ⟪J (fixedProjection τ w), y⟫_ℂ = ⟪J w, y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right J, ← ContinuousLinearMap.adjoint_inner_right J]
  apply Eq.symm
  rw [← sub_eq_zero, ← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero w (J.adjoint y) (ha y)

/-- Include the fixed fibre and project back onto the space of sections. -/
def fixedFibreReturn : Lp W 2 ν →L[ℂ] H :=
  H.orthogonalProjectionOnto.comp ((W).subtypeL.compLpL 2 ν)

include he in
/-- A section fixed by the group takes values in the fixed fibre almost
everywhere, so the two maps compose to the identity on fixed sections. -/
theorem fixedFibreReturn_projection [TopologicalSpace U] [SeparableSpace U]
    (hc : ∀ z, Continuous fun u => σ u z) (w : H) (hw : ∀ u, τ u w = w) :
    fixedFibreReturn σ ν H (fixedFibreProjection σ ν H w) = w := by
  have h (n : ℕ) : ∀ᵐ x ∂ν, σ (denseSeq U n) (w.val x) = w.val x := by
    have h' := he (denseSeq U n) w
    rw [hw] at h'
    exact h'.symm
  have hl : (W).subtypeL.compLpL 2 ν (fixedFibreProjection σ ν H w) = w.val := by
    apply Lp.ext
    filter_upwards [(W).subtypeL.coeFn_compLpL (fixedFibreProjection σ ν H w),
      fixedFibreProjection_ae σ ν H w, ae_all_iff.mpr h] with x hx hy hz
    rw [hx, hy]
    have hf : w.val x ∈ W := by
      intro u
      exact congrFun ((denseRange_denseSeq U).equalizer (hc (w.val x))
        (continuous_const (y := w.val x)) (funext hz)) u
    exact fixedProjection_eq_self σ hf
  exact (congrArg H.orthogonalProjectionOnto hl).trans
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w)

end Sections
end Langlands.Analysis
