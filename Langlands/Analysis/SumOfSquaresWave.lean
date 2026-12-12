import Langlands.Analysis.ResolventWave
import Langlands.Analysis.SumOfSquaresResolvent

/-! # The resolvent wave in the joint graph -/

noncomputable section

open Function
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.SumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {D : Submodule ℂ H} (X : ι → D →ₗ[ℂ] D)

local notation "J" => inclusion X
local notation "S" => resolvent X
local notation "Jadj" => ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := energySpace X) (F := H) J
local notation "hS" => resolvent_isPositive X

/-- The lift of the displacement to the joint graph for initial data `S³ v`. -/
def waveLift (b t : ℝ) (v : H) : energySpace X :=
  Jadj (ResolventWave.displacement hS b t v)

/-- The velocity of `waveLift` in the joint graph. -/
def waveVelocityLift (b t : ℝ) (v : H) : energySpace X :=
  Jadj (ResolventWave.velocity hS b t v)

/-- The acceleration of `waveLift` in the joint graph. -/
def waveAccelerationLift (b t : ℝ) (v : H) : energySpace X :=
  Jadj (ResolventWave.acceleration hS b t v)

theorem inclusion_waveLift (hD : Dense (D : Set H)) (b t : ℝ) (v : H) :
    J (waveLift X b t v) = ResolventWave.wave hS b t ((S ^ 3) v) := by
  have h := denseRange_resolvent X hD
  change S (ResolventWave.displacement hS b t v) = _
  rw [← ResolventWave.wave_apply_sq hS h b t v, pow_succ' S 2]
  exact DFunLike.congr_fun (ResolventWave.wave_commute hS h (Commute.refl S) b t).eq.symm
    ((S ^ 2) v)

theorem hasDerivAt_waveLift (b t : ℝ) (v : H) :
    HasDerivAt (fun s => waveLift X b s v) (waveVelocityLift X b t v) t := by
  have hd := ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (ResolventWave.hasDerivAt_displacement hS b t)
  exact (ContinuousLinearMap.restrictScalars ℝ Jadj).hasFDerivAt.comp_hasDerivAt t hd

theorem hasDerivAt_waveVelocityLift (b t : ℝ) (v : H) :
    HasDerivAt (fun s => waveVelocityLift X b s v) (waveAccelerationLift X b t v) t :=
  (ContinuousLinearMap.restrictScalars ℝ Jadj).hasFDerivAt.comp_hasDerivAt t
    (ResolventWave.hasDerivAt_velocity_apply hS b t v)

@[simp] theorem waveVelocityLift_zero (b : ℝ) (v : H) : waveVelocityLift X b 0 v = 0 := by
  simp [waveVelocityLift, ResolventWave.velocity_zero]

omit [CompleteSpace H] in
private theorem inner_energySpace (z w : energySpace X) :
    ⟪z, w⟫_ℂ = ⟪J z, J w⟫_ℂ + ∑ i, ⟪weakDerivative X i z, weakDerivative X i w⟫_ℂ := by
  change ⟪z.val, w.val⟫_ℂ = _
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The weak equation for the lift, tested against an arbitrary element of the joint graph. -/
theorem inner_inclusion_waveAccelerationLift (b t : ℝ) (v : H) (w : energySpace X) :
    ⟪J w, J (waveAccelerationLift X b t v)⟫_ℂ =
      (b - 1) • ⟪J w, J (waveLift X b t v)⟫_ℂ -
        ∑ i, ⟪weakDerivative X i w, weakDerivative X i (waveLift X b t v)⟫_ℂ := by
  have hacc : J (waveAccelerationLift X b t v) =
      b • J (waveLift X b t v) - ResolventWave.displacement hS b t v :=
    DFunLike.congr_fun (ResolventWave.resolvent_mul_acceleration hS b t) v
  have htest : ⟪J w, ResolventWave.displacement hS b t v⟫_ℂ =
      ⟪w, waveLift X b t v⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right (𝕜 := ℂ) (E := energySpace X) (F := H)
      J w (ResolventWave.displacement hS b t v)).symm
  rw [hacc, inner_sub_right, inner_smul_right_eq_smul, htest, inner_energySpace,
    sub_smul, one_smul]
  abel

/-- Every element of the common domain lies in the range of each power of the resolvent. -/
theorem exists_resolvent_pow_eq_domain
    (hX : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ)
    (n : ℕ) (x : D) : ∃ v : H, (S ^ n) v = (x : H) := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
      obtain ⟨v, hv⟩ := ih (x - ∑ i, X i (X i x))
      refine ⟨v, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hv, resolvent_apply_sub_sum hX]

theorem waveLift_zero_eq_fromDomain (hD : Dense (D : Set H))
    (hX : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ)
    (b : ℝ) {v : H} {x : D} (hv : (S ^ 3) v = (x : H)) :
    waveLift X b 0 v = fromDomain X x := by
  apply inclusion_injective hD hX
  rw [inclusion_waveLift X hD, ResolventWave.wave_zero hS (denseRange_resolvent X hD),
    one_apply_eq_self, inclusion_fromDomain, hv]

end Langlands.Analysis.SumOfSquares
