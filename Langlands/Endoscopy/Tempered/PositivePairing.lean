import Langlands.Endoscopy.Tempered.PositivePairingStatement

/-! # Positive rescaling of a paired extension

Rescaling the extensions and the source distributions by the inverse of the
positive real `c = u * t / s` preserves the character identity. A finite paired
realization of one extension makes its power the identity, and a nonzero
functional fixed on an occurrence of the rescaled extension then forces `c = 1`.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange

universe m v j y x k d

/-- An operator with a finite paired realization `λ(w) R(w)` has a positive
power equal to the identity. -/
private theorem pairedOrder {V : Type v} [AddCommGroup V] [Module ℂ V]
    {A : Module.End ℂ V} (data : FinitePairedAction.{v,k} A) :
    ∃ n : ℕ, 0 < n ∧ A ^ n = 1 := by
  let _ := data.group
  obtain ⟨n, hn, hpow⟩ := data.finite.exists_pow_eq_one
  refine ⟨n, hn, ?_⟩
  rw [data.value, smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, hpow,
    map_one, map_one, Units.val_one, one_smul]

/-- If `A (i z) = c • i (C z)` for an injection `i`, the operator `A` has a
finite paired realization and a nonzero functional is fixed by `C`, then the
positive real `c` equals one. -/
private theorem fixedRescaling {V : Type v} [AddCommGroup V] [Module ℂ V]
    {A : Module.End ℂ V} (data : FinitePairedAction.{v,k} A)
    {c : ℝ} (hc : 0 < c)
    {X : Type d} [AddCommGroup X] [Module ℂ X]
    (i : X →ₗ[ℂ] V) (C : Module.End ℂ X) (ω : Module.Dual ℂ X)
    (hi : Function.Injective i) (he : ∀ z, A (i z) = (c : ℂ) • i (C z))
    (hw : ω ≠ 0) (hfix : ∀ z, ω (C z) = ω z) : c = 1 := by
  obtain ⟨n, hn, hpow⟩ := pairedOrder data
  have hiter (l : ℕ) (z : X) : (A ^ l) (i z) = (c : ℂ) ^ l • i ((C ^ l) z) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ' A, pow_succ' C, Module.End.mul_apply, Module.End.mul_apply,
        ih, map_smul, he, smul_smul, pow_succ]
  have hfun (l : ℕ) (z : X) : ω ((C ^ l) z) = ω z := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ', Module.End.mul_apply, hfix, ih]
  obtain ⟨z, hz⟩ : ∃ z, ω z ≠ 0 := by
    by_contra! h
    exact hw (LinearMap.ext h)
  have hz' : z = (c : ℂ) ^ n • (C ^ n) z := by
    apply hi
    rw [map_smul, ← hiter, hpow, Module.End.one_apply]
  have hω := congrArg ω hz'
  rw [map_smul, hfun, smul_eq_mul] at hω
  have hone : (c : ℂ) ^ n = 1 := mul_right_cancel₀ hz (hω.symm.trans (one_mul _).symm)
  apply (pow_left_inj₀ hc.le zero_le_one hn.ne').mp
  rw [one_pow]
  exact_mod_cast hone

/-- Proof of `PositivePairingStatement`: rescale by `c⁻¹`, and use one finite
paired occurrence with a fixed nonzero functional to show `c = 1`. -/
theorem positivePairing : PositivePairingStatement.{m,v,j,y,x,k,d} := by
  intro M _ _ _ _ _ _ _ _ μ _ J _ V _ _ ρ hρ θ A Y _ Ξ F D T hT s t u hs ht hu
  let c := u * t / s
  have hc : 0 < c := by unfold c; positivity
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let B : ∀ a, Extension θ (ρ a) := fun a =>
    Representation.Equiv.mk
      ((A a).toLinearEquiv.trans (LinearEquiv.smulOfUnit (Units.mk0 (c : ℂ)⁻¹ (inv_ne_zero hc'))))
      (fun g => by
        ext z
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.trans_apply, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply,
          Units.smul_def, map_smul]
        exact congrArg (fun y => (c : ℂ)⁻¹ • y) (LinearMap.congr_fun ((A a).isIntertwining' g) z))
  have hB (a : J) : (B a).toLinearMap = (c : ℂ)⁻¹ • (A a).toLinearMap := by
    ext z
    rfl
  have hscale : (c : ℂ)⁻¹ * u * t = (s : ℂ) := by
    have hcs : (c : ℂ) * s = (u : ℂ) * t := by
      exact_mod_cast div_mul_cancel₀ (u * (t : ℝ)) (show (s : ℝ) ≠ 0 by positivity)
    rw [mul_assoc, ← hcs, inv_mul_cancel_left₀ hc']
  refine ⟨B, fun ξ => (c : ℂ)⁻¹ • F ξ, (c : ℂ)⁻¹ * u, hB, fun _ _ => rfl, ?_, hscale, ?_, ?_⟩
  · intro ξ f z hz
    rw [LinearMap.smul_apply, smul_eq_mul, hz, mul_assoc]
  · intro f g h
    have hm (ξ : Ξ) : F ξ f = D ξ ((c : ℂ) • g) := by
      rw [map_smul, ← h ξ, LinearMap.smul_apply, smul_inv_smul₀ hc']
    simp_rw [hB, twistedDistribution_smul, LinearMap.smul_apply]
    rw [← Finset.smul_sum, hT _ _ hm, map_smul, inv_smul_smul₀ hc']
  · intro a data X _ _ i C ω hi he hw hfix
    have hA (z : X) : (A a).toLinearMap (i z) = (c : ℂ) • i (C z) := by
      rw [he]
      change _ = (c : ℂ) • (B a).toLinearMap (i z)
      rw [hB, LinearMap.smul_apply, smul_inv_smul₀ hc']
    have hone := fixedRescaling data hc i C ω hi hA hw hfix
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hone, Complex.ofReal_one, inv_one, one_mul] using hscale
    · intro b
      rw [hB, hone, Complex.ofReal_one, inv_one, one_smul]
    · simp only [hone, Complex.ofReal_one, inv_one, one_smul]

end Langlands.Endoscopy.Tempered
