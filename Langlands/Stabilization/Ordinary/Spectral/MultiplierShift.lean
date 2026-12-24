import Langlands.Stabilization.Ordinary.Spectral.TailEstimate

/-! Multipliers under an isometry of Cartan spaces and an imaginary translation. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Classical ComplexConjugate

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Group W']

/-- Isometric coordinates in which the auxiliary Weyl action comes from
the source and fixes the imaginary translation. -/
structure Shift (ρ : W →* V ≃ₗᵢ[ℝ] V) (σ : W' →* V' ≃ₗᵢ[ℝ] V') where
  e : V' ≃ₗᵢ[ℝ] V
  η : V' →L[ℝ] ℂ
  imaginary : ∀ v, (η v).re = 0
  fixed : ∀ w v, η (σ w v) = η v
  action : ∀ w, ∃ u, ∀ v, e (σ w v) = ρ u (e v)

namespace Shift

variable {ρ : W →* V ≃ₗᵢ[ℝ] V} {σ : W' →* V' ≃ₗᵢ[ℝ] V'} (S : Shift ρ σ)
  {r N R U : ℝ} {g : V → ℂ}

def radius : ℝ := ‖Complex.imCLM.comp S.η‖

theorem nonneg : 0 ≤ S.radius := norm_nonneg _

def push (g : V → ℂ) (v : V') : ℂ := Complex.exp (-S.η v) * g (S.e v)

theorem bounded (hg : BoundedTest ρ N g) : BoundedTest σ N (S.push g) where
  smooth := (Complex.contDiff_exp.comp S.η.contDiff.neg).mul
    (hg.smooth.comp S.e.toContinuousLinearEquiv.contDiff)
  bound := by
    intro v hv
    rw [← S.e.norm_map v]
    exact hg.bound _ fun h => hv (by rw [push, h, mul_zero])
  invariant := by
    intro w v
    obtain ⟨u, hu⟩ := S.action w
    rw [push, S.fixed, hu, hg.invariant, push]

def back (z : V' →L[ℝ] ℂ) : V →L[ℝ] ℂ :=
  (z - S.η).comp S.e.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem back_apply (z : V' →L[ℝ] ℂ) (v : V') : S.back z (S.e v) = z v - S.η v := by
  change z (S.e.symm (S.e v)) - S.η (S.e.symm (S.e v)) = _
  rw [S.e.symm_apply_apply]

def restrict (y : HermitianStrip σ r) : HermitianStrip ρ r where
  z := S.back y.z
  bound := by
    intro v
    obtain ⟨x, rfl⟩ := S.e.surjective v
    rw [S.back_apply, Complex.sub_re, S.imaginary, sub_zero, S.e.norm_map]
    exact y.bound x
  hermitian := by
    obtain ⟨w, hw⟩ := y.hermitian
    obtain ⟨u, hu⟩ := S.action w
    refine ⟨u, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := S.e.surjective v
    have he : conj (S.η x) = -S.η x := by apply Complex.ext <;> simp [S.imaginary]
    rw [← hu, S.back_apply, S.back_apply, hw, S.fixed, map_sub, he]
    ring

/-- The reverse triangle inequality suffices for transport of a cutoff. -/
theorem height (z : V' →L[ℝ] ℂ) :
    ‖Complex.imCLM.comp z‖ ≤ ‖Complex.imCLM.comp (S.back z)‖ + S.radius := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) S.nonneg) fun v => ?_
  have he : Complex.imCLM.comp z v =
      Complex.imCLM.comp (S.back z) (S.e v) + Complex.imCLM.comp S.η v := by
    change (z v).im = (S.back z (S.e v)).im + (S.η v).im
    rw [S.back_apply, Complex.sub_im, sub_add_cancel]
  rw [he, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((Complex.imCLM.comp S.η).le_opNorm v))
  simpa only [S.e.norm_map] using (Complex.imCLM.comp (S.back z)).le_opNorm (S.e v)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V'] [MeasurableSpace V'] [BorelSpace V']

theorem transform (g : V → ℂ) (z : V' →L[ℝ] ℂ) :
    laplace (S.push g) z = laplace g (S.back z) := by
  unfold laplace
  rw [← S.e.measurePreserving.integral_comp S.e.toHomeomorph.measurableEmbedding
    (fun v => Complex.exp (S.back z v) * g v)]
  simp only [push, S.back_apply, sub_eq_add_neg, Complex.exp_add, mul_assoc]

theorem shifted (g : V → ℂ) (z : V →L[ℝ] ℂ) :
    laplace (S.push g) (z.comp S.e.toContinuousLinearEquiv.toContinuousLinearMap + S.η) =
      laplace g z := by
  rw [S.transform]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := S.e.surjective v
  rw [S.back_apply]
  exact add_sub_cancel_right _ _

theorem tail (h : TailBound ρ r R g U) : TailBound σ r (R + S.radius) (S.push g) U := by
  intro y hy
  rw [S.transform]
  exact h (S.restrict y) (le_of_add_le_add_right (hy.trans (S.height y.z)))

theorem estimate {B : ℝ → (V → ℂ) → ℂ} {D : ℝ → (V' → ℂ) → ℂ}
    (hD : Estimate σ D)
    (he : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ t, 0 ≤ t →
      B t g = D (t + S.radius) (S.push g)) : Estimate ρ B := by
  obtain ⟨C, k, r, h⟩ := hD
  refine ⟨C, k, r, h.cost, h.growth, h.width, ?_, ?_⟩
  · intro R
    obtain ⟨s, hs⟩ := h.finite (R + S.radius)
    refine ⟨s.image (· - S.radius), fun N hN g hg t ht ht' hn =>
      Finset.mem_image.mpr ⟨t + S.radius, ?_, add_sub_cancel_right _ _⟩⟩
    rw [he N hN g hg t ht] at hn
    exact hs N hN _ (S.bounded hg) _ (add_nonneg ht S.nonneg)
      (add_le_add_left ht' _) hn
  · intro R hR N hN g hg U hU hu s hs
    have hm := h.tail _ (add_pos_of_pos_of_nonneg hR S.nonneg) N hN _ (S.bounded hg) U hU
      (S.tail hu) (s.map (Equiv.addRight S.radius).toEmbedding) (by
        intro t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ht
        exact add_lt_add_left (hs x hx) _)
    rw [Finset.sum_map] at hm
    exact le_trans (Finset.sum_le_sum fun t ht =>
      le_of_eq (congrArg norm (he N hN g hg t (hR.trans (hs t ht)).le))) hm

end Shift
end Langlands.Stabilization.Ordinary.Spectral.Multiplier
