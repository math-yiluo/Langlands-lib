import Langlands.Geometry.LambdaAdicWeilSheaf
import WeilConjectures.Mathlib.NumberTheory.Padics.Complex

/-! # Pure eigenvalues are Weil numbers

Proof of `Langlands.Geometry.LambdaAdicWeilSheaf.PureEigenvalueWeilNumberStatement`: an element
`α` of `ℚ̄_ℓ` all of whose complex images `ι α` have absolute value `q ^ (w / 2)` is algebraic
over `ℚ`, and every `ι (α ^ j)` is a Weil number of weight `w` for `q ^ j`.

Algebraicity: a transcendental `α` would be sent by some isomorphism `ℚ̄_ℓ ≃+* ℂ` to twice its
image under another one, of absolute value `2 q ^ (w / 2) ≠ q ^ (w / 2)`. Weil numbers: every
complex conjugate of `ι (α ^ j)` over `ℚ` is `ι' (α ^ j)` for another embedding `ι'`
(`PadicAlgCl.exists_ringHom_complex_apply_eq`), of absolute value `(q ^ (w / 2)) ^ j`.
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open Polynomial Cardinal Langlands.Cohomology.Weights

/-- An element of `ℚ̄_ℓ` transcendental over `ℚ` can be sent by a field isomorphism
`ℚ̄_ℓ ≃+* ℂ` to any complex number transcendental over `ℚ`. Both elements generate copies of the
rational function field `ℚ(X)`, a countable field, and the identification of these copies extends
to an isomorphism of the two algebraically closed fields of cardinality `𝔠`
(`IsAlgClosed.exists_ringEquiv_extend`). -/
theorem padicAlgCl_exists_ringEquiv_complex_apply_eq_of_transcendental (ℓ : ℕ) [Fact ℓ.Prime]
    {α : PadicAlgCl ℓ} (hα : Transcendental ℚ α) {z : ℂ} (hz : Transcendental ℚ z) :
    ∃ ι : PadicAlgCl ℓ ≃+* ℂ, ι α = z := by
  let F := FractionRing ℚ[X]
  have hinjα : Function.Injective (aeval α : ℚ[X] →ₐ[ℚ] PadicAlgCl ℓ) :=
    transcendental_iff_injective.1 hα
  have hinjz : Function.Injective (aeval z : ℚ[X] →ₐ[ℚ] ℂ) :=
    transcendental_iff_injective.1 hz
  let fα : F →ₐ[ℚ] PadicAlgCl ℓ := IsFractionRing.liftAlgHom hinjα
  let fz : F →ₐ[ℚ] ℂ := IsFractionRing.liftAlgHom hinjz
  let : Algebra F (PadicAlgCl ℓ) := fα.toRingHom.toAlgebra
  have hF : #F ≤ ℵ₀ := by
    rw [IsFractionRing.cardinalMk ℚ[X] F]
    exact Polynomial.cardinalMk_le_max.trans (by rw [Cardinal.mkRat, max_self])
  have hK : ℵ₀ < #(PadicAlgCl ℓ) := by
    rw [PadicAlgCl.mk_eq_continuum]
    exact Cardinal.aleph0_lt_continuum
  have hKL : Nonempty (PadicAlgCl ℓ ≃ ℂ) :=
    Cardinal.eq.1 (by rw [PadicAlgCl.mk_eq_continuum, Cardinal.mk_complex])
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_ringEquiv_extend hF hK hKL fz.toRingHom
  refine ⟨ι, ?_⟩
  have h := hι (algebraMap ℚ[X] F X)
  have h1 : algebraMap F (PadicAlgCl ℓ) (algebraMap ℚ[X] F X) = α := by
    change fα (algebraMap ℚ[X] F X) = α
    simp [fα, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have h2 : fz.toRingHom (algebraMap ℚ[X] F X) = z := by
    change fz (algebraMap ℚ[X] F X) = z
    simp [fz, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rw [h1, h2] at h
  exact h

/-- **Pure eigenvalues are Weil numbers**: proof of `PureEigenvalueWeilNumberStatement`. -/
theorem pureEigenvalueWeilNumber : PureEigenvalueWeilNumberStatement := by
  intro ℓ _ q hq w α hα
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : 0 < (q : ℝ) ^ ((w : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (zero_lt_one.trans hq)) _
  -- algebraicity
  have halg : IsAlgebraic ℚ α := by
    by_contra hT
    obtain ⟨ι₀⟩ := PadicAlgCl.nonempty_ringEquiv_complex ℓ
    have hz : Transcendental ℚ (ι₀ α) := by
      intro h
      exact hT ((isAlgebraic_algHom_iff (ι₀.toRingHom.toRatAlgHom) ι₀.injective).1 h)
    have hz2 : Transcendental ℚ (2 * ι₀ α) := by
      intro h
      apply hz
      have h' := (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) ((2 : ℚ)⁻¹)).mul h
      have e : algebraMap ℚ ℂ (2 : ℚ)⁻¹ * (2 * ι₀ α) = ι₀ α := by
        rw [map_inv₀, map_ofNat, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
      rwa [e] at h'
    obtain ⟨ι, hι⟩ := padicAlgCl_exists_ringEquiv_complex_apply_eq_of_transcendental ℓ hT hz2
    have e1 := hα ι₀.toRingHom
    have e2 := hα ι.toRingHom
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
    rw [hι, norm_mul, e1] at e2
    norm_num at e2
    linarith
  refine ⟨halg, fun j ι => ?_⟩
  have hint : IsIntegral ℚ (α ^ j) := (halg.pow j).isIntegral
  refine ⟨(hint.map ι.toRatAlgHom).isAlgebraic, fun z' hz' => ?_⟩
  rw [show ι (α ^ j) = ι.toRatAlgHom (α ^ j) from rfl,
    minpoly.algHom_eq _ ι.injective] at hz'
  obtain ⟨ι', hι'⟩ := PadicAlgCl.exists_ringHom_complex_apply_eq ℓ hint hz'
  rw [HasComplexWeight, radius, ← hι', map_pow, norm_pow, hα ι', Nat.cast_pow,
    ← Real.rpow_natCast ((q : ℝ) ^ ((w : ℝ) / 2)) j, ← Real.rpow_mul hq0,
    ← Real.rpow_natCast (q : ℝ) j, ← Real.rpow_mul hq0, mul_comm]

end Langlands.Geometry.LambdaAdicWeilSheaf
