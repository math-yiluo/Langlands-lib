import Langlands.Stabilization.Ordinary.Spectral.LaplaceSelection

/-! # Pulling multipliers through affine maps of Cartan parameters -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Langlands.Stabilization.Ordinary.Spectral.DiscretePowers

open Multiplier

variable {V W Ω V' W' Ω' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Group W] [Group W']
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {ρ' : W' →* V' ≃ₗᵢ[ℝ] V'}

/-- The parameter of the auxiliary group maps to a Weyl translate of an
isometric identification followed by addition of a fixed linear functional.
The Weyl element may depend on the auxiliary label. -/
structure CartanTransport (Z : Representatives ρ Ω) (Z' : Representatives ρ' Ω')
    (push : Ω' → Ω) where
  e : V' ≃ₗᵢ[ℝ] V
  shift : V' →L[ℝ] ℂ
  equivariant : ∀ a, ∃ w, ∀ u, e (ρ' a u) = ρ w (e u)
  invariant : ∀ a u, shift (ρ' a u) = shift u
  label : ∀ κ, ∃ w, ∀ u, Z.z (push κ) (ρ w (e u)) = Z'.z κ u + shift u

namespace CartanTransport

variable {Z : Representatives ρ Ω} {Z' : Representatives ρ' Ω'} {push : Ω' → Ω}
  (T : CartanTransport Z Z' push)

include T in
theorem strip (r : ℝ) : ∃ R : ℝ, ∀ κ, ‖Complex.reCLM.comp (Z'.z κ)‖ ≤ r →
    ‖Complex.reCLM.comp (Z.z (push κ))‖ ≤ R := by
  let s := ‖Complex.reCLM.comp T.shift‖
  refine ⟨max r 0 + s, fun κ hκ => ?_⟩
  obtain ⟨w, hw⟩ := T.label κ
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (le_max_right _ _) (norm_nonneg _))
  intro x
  obtain ⟨u, rfl⟩ := (T.e.trans (ρ w)).surjective x
  change ‖(Z.z (push κ) (ρ w (T.e u))).re‖ ≤ (max r 0 + s) * ‖ρ w (T.e u)‖
  rw [hw, Complex.add_re, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((Complex.reCLM.comp (Z'.z κ)).le_of_opNorm_le (hκ.trans (le_max_left _ _)) u)
    ((Complex.reCLM.comp T.shift).le_opNorm u))

/-- The positive sign is for the convention `laplace f z = ∫ x, exp (z x) * f x`. -/
def pull (f : V → ℂ) (u : V') : ℂ := Complex.exp (T.shift u) * f (T.e u)

theorem bounded {N : ℝ} {f : V → ℂ} (hf : BoundedTest ρ N f) :
    BoundedTest ρ' N (T.pull f) := by
  refine ⟨(Complex.contDiff_exp.comp T.shift.contDiff).mul
    (hf.smooth.comp T.e.toContinuousLinearEquiv.contDiff), ?_, ?_⟩
  · intro u hu
    have h : f (T.e u) ≠ 0 := fun h => hu (by simp [pull, h])
    simpa using hf.bound (T.e u) h
  · intro a u
    obtain ⟨w, hw⟩ := T.equivariant a
    rw [pull, pull, T.invariant, hw, hf.invariant]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V'] [MeasurableSpace V'] [BorelSpace V']

theorem laplace_pull {N : ℝ} {f : V → ℂ} (hf : BoundedTest ρ N f) (κ : Ω') :
    laplace (T.pull f) (Z'.z κ) = laplace f (Z.z (push κ)) := by
  obtain ⟨w, hw⟩ := T.label κ
  let l := T.e.trans (ρ w)
  unfold laplace
  rw [← l.measurePreserving.integral_comp l.toHomeomorph.measurableEmbedding
    (fun x => Complex.exp (Z.z (push κ) x) * f x)]
  apply integral_congr_ae
  filter_upwards with u
  change Complex.exp (Z'.z κ u) * T.pull f u =
    Complex.exp (Z.z (push κ) (ρ w (T.e u))) * f (ρ w (T.e u))
  rw [pull, hw, hf.invariant, Complex.exp_add, mul_assoc]

end CartanTransport
end Langlands.Stabilization.Ordinary.Spectral.DiscretePowers
