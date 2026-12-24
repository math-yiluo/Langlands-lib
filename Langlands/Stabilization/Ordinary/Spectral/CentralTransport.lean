import Langlands.Stabilization.Ordinary.Spectral.CartanTransport
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Transport of multipliers across extra central directions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open MeasureTheory
open scoped ContDiff NNReal

namespace Langlands.Stabilization.Ordinary.Spectral.DiscretePowers

open Multiplier

variable {V W Ω V' W' Ω' U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Group W] [Group W']
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {ρ' : W' →* V' ≃ₗᵢ[ℝ] V'}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A fixed central character on an additional summand `U`. The linear
identification need not preserve either the norms or the volume measures. -/
structure CentralTransport (Z : Representatives ρ Ω) (Z' : Representatives ρ' Ω')
    (push : Ω' → Ω) (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  e : (V × U) ≃L[ℝ] V'
  shift : V →L[ℝ] ℂ
  central : U →L[ℝ] ℂ
  equivariant : ∀ a, ∃ w, ∀ x u, ρ' a (e (x,u)) = e (ρ w x,u) ∧ shift (ρ w x) = shift x
  label : ∀ κ, ∃ w, ∀ x u, Z'.z κ (e (x,u)) + shift x = Z.z (push κ) (ρ w x) + central u

variable {Z : Representatives ρ Ω} {Z' : Representatives ρ' Ω'} {push : Ω' → Ω}

namespace CentralTransport

variable (T : CentralTransport Z Z' push U)

include T in
theorem strip (r : ℝ) : ∃ R : ℝ, ∀ κ, ‖Complex.reCLM.comp (Z'.z κ)‖ ≤ r →
    ‖Complex.reCLM.comp (Z.z (push κ))‖ ≤ R := by
  let s := ‖Complex.reCLM.comp T.shift‖
  refine ⟨max r 0 * ‖T.e.toContinuousLinearMap‖ + s, fun κ hκ => ?_⟩
  obtain ⟨w, hw⟩ := T.label κ
  have hr : 0 ≤ max r 0 := le_max_right _ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold s; positivity)
  intro y
  obtain ⟨x, rfl⟩ := (ρ w).surjective y
  have he : Z.z (push κ) (ρ w x) = Z'.z κ (T.e (x,0)) + T.shift x := by
    simpa using (hw x 0).symm
  change ‖(Z.z (push κ) (ρ w x)).re‖ ≤ _
  rw [he, Complex.add_re, LinearIsometryEquiv.norm_map, add_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((Complex.reCLM.comp T.shift).le_opNorm _))
  refine ((Complex.reCLM.comp (Z'.z κ)).le_of_opNorm_le
    (hκ.trans (le_max_left _ _)) (T.e (x,0))).trans (mul_le_mul_of_nonneg_left ?_ hr)
  simpa using T.e.toContinuousLinearMap.le_opNorm (x,0)

end CentralTransport

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V'] [MeasurableSpace V'] [BorelSpace V']

/-- Analytic data used to pass from a multiplier at one site to the
corresponding multiplier at the auxiliary site. -/
structure MultiplierPullback (Z : Representatives ρ Ω) (Z' : Representatives ρ' Ω')
    (push : Ω' → Ω) where
  strip : ∀ r : ℝ, ∃ R : ℝ, ∀ κ, ‖Complex.reCLM.comp (Z'.z κ)‖ ≤ r →
    ‖Complex.reCLM.comp (Z.z (push κ))‖ ≤ R
  pull : (V → ℂ) → V' → ℂ
  bounded : ∀ N : ℝ, 0 < N → ∀ f, BoundedTest ρ N f → ∃ M : ℝ, 0 < M ∧ BoundedTest ρ' M (pull f)
  transform : ∀ N : ℝ, 0 < N → ∀ f, BoundedTest ρ N f → ∀ κ,
    laplace (pull f) (Z'.z κ) = laplace f (Z.z (push κ))

def CartanTransport.toPullback (T : CartanTransport Z Z' push) : MultiplierPullback Z Z' push :=
  ⟨T.strip, T.pull, fun N hN _ hf => ⟨N, hN, T.bounded hf⟩, fun _ _ _ hf => T.laplace_pull hf⟩

namespace CentralTransport

variable [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
  (T : CentralTransport Z Z' push U)

/-- Comparison factor for product volume in the given coordinates. -/
private theorem coordinates (e : (V × U) ≃L[ℝ] V') : ∃ c : ℂ, ∀ g : V' → ℂ,
    (∫ y, c * g y) = ∫ p, g (e p) ∂(volume.prod volume) := by
  let μ : Measure V' := (volume.prod volume).map e
  let c := Measure.addHaarScalarFactor μ volume
  have he : μ = c • volume := Measure.isAddLeftInvariant_eq_smul μ volume
  refine ⟨(c : ℝ), fun g => ?_⟩
  have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [integral_const_mul, ← hem.integral_map]
  change _ = ∫ y, g y ∂μ
  rw [he, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

include T in
theorem exists_pullback : Nonempty (MultiplierPullback Z Z' push) := by
  obtain ⟨c, hc⟩ := coordinates T.e
  obtain ⟨b, hb, hbK, hbξ⟩ := exists_laplace_one T.central
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport b) from hbK).bddAbove_image
    continuous_norm.continuousOn
  let q (f : V → ℂ) (y : V') :=
    Complex.exp (T.shift (T.e.symm y).1) * f (T.e.symm y).1 * b (T.e.symm y).2
  refine ⟨⟨T.strip, fun f y => c * q f y, ?_, ?_⟩⟩
  · intro N _ f hf
    refine ⟨max 1 (‖T.e.toContinuousLinearMap‖ * max N B),
      one_pos.trans_le (le_max_left _ _), ?_, ?_, ?_⟩
    · have h₁ : ContDiff ℝ ∞ (fun y => (T.e.symm y).1) := contDiff_fst.comp T.e.symm.contDiff
      have h₂ : ContDiff ℝ ∞ (fun y => (T.e.symm y).2) := contDiff_snd.comp T.e.symm.contDiff
      exact contDiff_const.mul (((Complex.contDiff_exp.comp (T.shift.contDiff.comp h₁)).mul
        (hf.smooth.comp h₁)).mul (hb.comp h₂))
    · intro y hy
      obtain ⟨⟨x,u⟩, rfl⟩ := T.e.surjective y
      simp only [q, T.e.symm_apply_apply] at hy
      have hx : f x ≠ 0 := fun h => hy (by simp [h])
      have hu : b u ≠ 0 := fun h => hy (by simp [h])
      have hq : ‖(x,u)‖ ≤ max N B := max_le_max (hf.bound x hx) (hB ⟨u, subset_closure hu, rfl⟩)
      exact (T.e.toContinuousLinearMap.le_opNorm (x,u)).trans
        ((mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans (le_max_right _ _))
    · intro a y
      obtain ⟨⟨x,u⟩, rfl⟩ := T.e.surjective y
      obtain ⟨w, hw⟩ := T.equivariant a
      simp only [q, (hw x u).1, T.e.symm_apply_apply, (hw x u).2, hf.invariant]
  · intro N _ f hf κ
    obtain ⟨w, hw⟩ := T.label κ
    let g (y : V') := Complex.exp (Z'.z κ y) * q f y
    have hcomp : laplace (fun x => f x) ((Z.z (push κ)).comp (ρ w).toContinuousLinearMap) =
        laplace f (Z.z (push κ)) := by
      have hi := laplace_comp f (ρ w) (z := (Z.z (push κ)).comp (ρ w).toContinuousLinearMap)
        (z' := Z.z (push κ)) (fun _ => rfl)
      rwa [show f ∘ ρ w = f from funext (hf.invariant w)] at hi
    calc
      _ = ∫ y, c * g y := by
        unfold laplace
        apply integral_congr_ae
        filter_upwards with y
        exact mul_left_comm _ _ _
      _ = ∫ p, g (T.e p) ∂(volume.prod volume) := hc _
      _ = ∫ p : V × U, (Complex.exp (Z.z (push κ) (ρ w p.1)) * f p.1) *
          (Complex.exp (T.central p.2) * b p.2) ∂(volume.prod volume) := by
        apply integral_congr_ae
        filter_upwards with p
        simp only [g, q, T.e.symm_apply_apply, ← mul_assoc, ← Complex.exp_add, hw]
        rw [Complex.exp_add]
        ring
      _ = _ := by
        rw [integral_prod_mul (fun x => Complex.exp (Z.z (push κ) (ρ w x)) * f x)
          (fun u => Complex.exp (T.central u) * b u)]
        change laplace f ((Z.z (push κ)).comp (ρ w).toContinuousLinearMap) *
          laplace b T.central = _
        rw [hbξ, mul_one]
        exact hcomp

end CentralTransport
end Langlands.Stabilization.Ordinary.Spectral.DiscretePowers
