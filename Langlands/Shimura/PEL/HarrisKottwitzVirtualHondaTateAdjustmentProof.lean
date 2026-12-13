import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAdjustment
import Langlands.Global.Factors.HeckeDivisorClasses

/-! # Principalizing the part of a virtual generator above the residue prime -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
open Langlands.Global.HeckeDivisor Langlands.ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped NumberField ComplexConjugate

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {M : Type} [Field M] [NumberField M]

private theorem valuation_of_principal (v : HeightOneSpectrum (𝓞 M)) (a : Mˣ) :
    v.valuation M (a : M) = WithZero.exp (-(principalDivisor a v)) := by
  have hv := valued_units v (ideleCoordinate v (IdeleGroup.unitEmbedding (𝓞 M) M a))
  rw [ideleCoordinate_unitEmbedding] at hv
  have hc : Valued.v (algebraMap M (v.adicCompletion M) (a : M)) =
      v.valuation M (a : M) := by
    simpa only [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply] using (valuedAdicCompletion_eq_valuation' (v := v) (a : M))
  rw [hc] at hv
  change _ = WithZero.exp (- -Multiplicative.toAdd (unitsExponent v
    (ideleCoordinate v (IdeleGroup.unitEmbedding (𝓞 M) M a))))
  rwa [neg_neg]

private theorem exists_p_part (p : ℕ) (g : Mˣ) :
    ∃ (h : ℕ) (x : Mˣ), 0 < h ∧ ∀ v : HeightOneSpectrum (𝓞 M),
      v.valuation M (x : M) = if v.valuation M (p : M) = 1 then 1
        else v.valuation M (g : M) ^ h := by
  classical
  let d := (principalDivisor g).filter (fun v => v.valuation M (p : M) ≠ 1)
  have hd (m : ℕ) : divisorClass (m • d) = divisorClass d ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, divisorClass_add, ih, pow_succ]
  let h := Nat.card (ClassGroup (𝓞 M))
  obtain ⟨x, hx⟩ := (mem_principalDivisors (h • d)).mp ((divisorClass_eq_one_iff _).mp
    ((hd h).trans pow_card_eq_one'))
  refine ⟨h, x, Nat.card_pos, fun v => ?_⟩
  rw [valuation_of_principal, hx, Finsupp.smul_apply, ← smul_neg, WithZero.exp_nsmul]
  by_cases hv : v.valuation M (p : M) = 1
  · simp [d, hv]
  · simp [d, hv, valuation_of_principal v g]

private theorem weil_of_conjugate_mul (j : M ≃+* M)
    (hj : ∀ (τ : M →+* ℂ) x, τ (j x) = conj (τ x))
    (a : M) (q : ℕ) (ha : a * j a = q) : IsWeilNumber q 1 a := by
  refine ⟨IsIntegral.of_finite ℚ a, fun τ => ?_⟩
  let : Algebra ℚ⟮a⟯ ℂ := τ.toRingHom.toAlgebra
  let f : M →ₐ[ℚ⟮a⟯] ℂ := IsAlgClosed.lift
  have he : f a = τ (AdjoinSimple.gen ℚ a) := f.commutes (AdjoinSimple.gen ℚ a)
  have hm := congrArg f ha
  rw [map_mul, map_natCast, show f (j a) = conj (f a) from hj f.toRingHom a,
    Complex.mul_conj, ← Complex.ofReal_natCast, Complex.ofReal_inj] at hm
  rw [← he, ← Real.sqrt_eq_rpow, ← hm, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

/-- The factor `π` can be taken to be `p^(r*h) * x / j x`, where the divisor
of `x` is `h` times the part of `div(g)` above `p`. -/
theorem virtualWeilAdjustment (M : Type) [Field M] [NumberField M] (j : M ≃+* M)
    (p r : ℕ) [Fact p.Prime] (g : Mˣ) : VirtualWeilAdjustmentStatement M j p r g := by
  intro _ hj hg
  obtain ⟨h, x, hh, hx⟩ := exists_p_part p g
  have hp : (p : M) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hjx : j x ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ j.injective x.isUnit.mem_nonZeroDivisors
  have hjj : j (j x) = (x : M) := by
    let f : M →+* ℂ := (IsAlgClosed.lift : M →ₐ[ℚ] ℂ).toRingHom
    apply f.injective
    rw [hj, hj, starRingEnd_self_apply]
  let π := Units.mk0 ((p : M) ^ (r * h) * (x : M) / j x)
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ hp) x.ne_zero) hjx)
  have he : (π : M) = (p : M) ^ (r * h) * (x : M) / j x := rfl
  have hnorm : (π : M) * j π = (p : M) ^ (r * (h + h)) := by
    rw [he, map_div₀, map_mul, map_pow, map_natCast, hjj, Nat.mul_add, pow_add]
    have hx0 := x.ne_zero
    field_simp
  have haway (v : HeightOneSpectrum (𝓞 M)) (hv : v.valuation M (p : M) = 1) :
      v.valuation M (π : M) = 1 := by
    have hv' : (finitePlaceEquiv j v).valuation M (p : M) = 1 := by
      rw [finitePlaceEquiv_valuation, map_natCast, hv]
    rw [he, map_div₀, map_mul, map_pow, ← finitePlaceEquiv_valuation, hx, hx, ite_eq_left hv,
      ite_eq_left hv', hv, one_pow, one_mul, div_one]
  have habove (v : HeightOneSpectrum (𝓞 M)) (hv : v.valuation M (p : M) ≠ 1) :
      v.valuation M (π : M) = v.valuation M (g : M) ^ (h + h) := by
    have hv' : (finitePlaceEquiv j v).valuation M (p : M) ≠ 1 := by
      rw [finitePlaceEquiv_valuation, map_natCast]
      exact hv
    have hn : v.valuation M (j g) ≠ 0 := by simp
    rw [he, map_div₀, map_mul, map_pow, ← finitePlaceEquiv_valuation, hx, hx, ite_eq_right hv,
      ite_eq_right hv', finitePlaceEquiv_valuation, pow_mul, ← (hg v hv).2, map_mul, mul_pow,
      pow_add, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have hi : IsIntegral ℤ (π : M) := by
    obtain ⟨a, ha⟩ := mem_integers_of_valuation_le_one (R := 𝓞 M) M (π : M) fun v => by
      by_cases hv : v.valuation M (p : M) = 1
      · exact (haway v hv).le
      · rw [habove v hv]
        exact pow_le_one₀ zero_le (hg v hv).1
    rw [← ha]
    exact a.property
  refine ⟨h + h, π, g ^ (h + h) / π, by omega, by rw [mul_div_cancel],
    hnorm, hi, weil_of_conjugate_mul j hj π _ (by simpa only [Nat.cast_pow] using hnorm),
    fun v => ⟨haway v, fun hv => ?_⟩⟩
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, map_div₀, map_pow, ← habove v hv,
    div_self (by simp)]

end Langlands.Shimura.PEL.KottwitzPointCount
