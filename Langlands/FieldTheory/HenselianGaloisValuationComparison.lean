import Langlands.FieldTheory.HenselianAutomorphismValuation
import Langlands.FieldTheory.IntegerValuationRealization
import Langlands.FieldTheory.FiniteGaloisValuationInvariance
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-! # Comparison of discrete valuations over a henselian Galois base -/

noncomputable section

open scoped NNReal WithZero

set_option autoImplicit false

namespace Langlands.FieldTheory

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

private theorem integerValuationToReal_le_one (w : Valuation E ℤᵐ⁰) (x : E) :
    integerValuationToReal w x ≤ 1 ↔ w x ≤ 1 :=
  WithZeroMulInt.toNNReal_le_one_iff (by norm_num : (1 : ℝ≥0) < 2)

private theorem integerValuationToReal_comap_le_one (w : Valuation E ℤᵐ⁰) (x : k) :
    ((integerValuationToReal w).comap (algebraMap k E)) x ≤ 1 ↔
      (w.comap (algebraMap k E)) x ≤ 1 :=
  integerValuationToReal_le_one w (algebraMap k E x)

/-- Raising every value to a positive integral power preserves the valuation ring. -/
theorem integerValuation_isEquiv_of_pow (v w : Valuation k ℤᵐ⁰) {e : ℕ} (he : 0 < e)
    (h : ∀ x, w x = v x ^ e) : w.IsEquiv v :=
  Valuation.isEquiv_iff_val_le_one.mpr fun {x} => by
    rw [h x, pow_le_one_iff_of_nonneg zero_le he.ne']

/-- Every integer valuation equivalent to a surjective normalization is a positive
integral power of that normalization. -/
theorem integerValuation_exists_pos_pow_of_isEquiv (v w : Valuation k ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : w.IsEquiv v) :
    ∃ e : ℕ, 0 < e ∧ ∀ x, w x = v x ^ e := by
  obtain ⟨π, hπ⟩ := hv (WithZero.exp (1 : ℤ))
  have hπw : 1 < w π := hw.one_lt_iff_one_lt.mpr (by simp [hπ])
  have hπ0 : w π ≠ 0 := (zero_lt_one.trans hπw).ne'
  have hlog : 0 < WithZero.log (w π) := by
    rw [← WithZero.log_one (M := ℤ)]
    exact (WithZero.log_lt_log one_ne_zero hπ0).mpr hπw
  let e := (WithZero.log (w π)).toNat
  have he : (e : ℤ) = WithZero.log (w π) := Int.toNat_of_nonneg hlog.le
  have he' : 0 < e := by omega
  refine ⟨e, he', fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, he'.ne']
  have hxv := v.ne_zero_iff.mpr hx
  have hvalue : w x = w (π ^ WithZero.log (v x)) := by
    apply hw.eq_iff.mpr
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_eq_mul, mul_one, WithZero.exp_log hxv]
  calc
    w x = w π ^ WithZero.log (v x) := hvalue.trans (map_zpow₀ _ _ _)
    _ = WithZero.exp (WithZero.log (v x) * (e : ℤ)) := by
      rw [he, ← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_log hπ0]
    _ = v x ^ e := by
      rw [mul_comm, ← nsmul_eq_mul, WithZero.exp_nsmul, WithZero.exp_log hxv]

/-- On a surjective integer valuation the exponent of a power is unique. -/
theorem integerValuation_pow_injective (v : Valuation k ℤᵐ⁰) (hv : Function.Surjective v)
    {m n : ℕ} (h : ∀ x : k, v x ^ m = v x ^ n) : m = n := by
  obtain ⟨x, hx⟩ := hv (WithZero.exp (1 : ℤ))
  have he := h x
  rw [hx, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at he
  exact_mod_cast (show (m : ℤ) = n by
    simpa only [nsmul_eq_mul, mul_one] using WithZero.exp_injective he)

private theorem finite_integerValuation_isEquiv_of_comap [FiniteDimensional k E] [IsGalois k E]
    (v : Valuation k ℤᵐ⁰) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (w₁ w₂ : Valuation E ℤᵐ⁰)
    (h₁ : (w₁.comap (algebraMap k E)).IsEquiv v)
    (h₂ : (w₂.comap (algebraMap k E)).IsEquiv v) :
    w₁.IsEquiv w₂ := by
  have hr₁ : ((integerValuationToReal w₁).comap (algebraMap k E)).IsEquiv
      (integerValuationToReal v) :=
    Valuation.isEquiv_iff_val_le_one.mpr fun {x} =>
      (integerValuationToReal_comap_le_one w₁ x).trans
        (h₁.le_one_iff_le_one.trans (integerValuationToReal_le_one v x).symm)
  have hr₂ : ((integerValuationToReal w₂).comap (algebraMap k E)).IsEquiv
      (integerValuationToReal v) :=
    Valuation.isEquiv_iff_val_le_one.mpr fun {x} =>
      (integerValuationToReal_comap_le_one w₂ x).trans
        (h₂.le_one_iff_le_one.trans (integerValuationToReal_le_one v x).symm)
  let : HenselianLocalRing (((integerValuationToReal w₁).comap
      (algebraMap k E)).valuationSubring) := by
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp hr₁, integerValuationToReal_valuationSubring]
    exact hH
  have hν : (integerValuationToReal v).IsNontrivial := by
    obtain ⟨x, hx⟩ := integerValuationToReal_exists_uniformizer v hv
    exact ⟨x, hx.1.ne', hx.2.1.ne⟩
  have hr := realValuation_isEquiv_of_comap_isEquiv
    (integerValuationToReal w₁) (integerValuationToReal w₂)
    (Valuation.isNontrivial_of_isEquiv hr₁.symm hν) (hr₁.trans hr₂.symm)
  exact Valuation.isEquiv_iff_val_le_one.mpr fun {x} =>
    (integerValuationToReal_le_one w₁ x).symm.trans
      (hr.le_one_iff_le_one.trans (integerValuationToReal_le_one w₂ x))

/-- Two discrete valuations on a Galois extension that restrict to equivalent
valuations at a common henselian base define the same valuation ring. -/
theorem integerValuation_isEquiv_of_comap_isEquiv [IsGalois k E]
    (v : Valuation k ℤᵐ⁰) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (w₁ w₂ : Valuation E ℤᵐ⁰)
    (h₁ : (w₁.comap (algebraMap k E)).IsEquiv v)
    (h₂ : (w₂.comap (algebraMap k E)).IsEquiv v) :
    w₁.IsEquiv w₂ := by
  apply Valuation.isEquiv_iff_val_le_one.mpr
  intro x
  let F := FiniteGaloisIntermediateField.adjoin k ({x} : Set E)
  let y : F := ⟨x, FiniteGaloisIntermediateField.subset_adjoin k ({x} : Set E) rfl⟩
  have hcomp (w : Valuation E ℤᵐ⁰) :
      (w.comap (algebraMap F E)).comap (algebraMap k F) = w.comap (algebraMap k E) := by
    rw [← Valuation.comap_comp, ← IsScalarTower.algebraMap_eq]
  have hF := finite_integerValuation_isEquiv_of_comap v hv hH
    (w₁.comap (algebraMap F E)) (w₂.comap (algebraMap F E))
    (hcomp w₁ ▸ h₁) (hcomp w₂ ▸ h₂)
  exact hF.le_one_iff_le_one (x := y)

/-- A surjective integer normalization above a henselian base is invariant
under all automorphisms over the base. -/
theorem integerValuation_invariant_of_henselian [IsGalois k E]
    (v : Valuation k ℤᵐ⁰) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (w : Valuation E ℤᵐ⁰)
    (hw : Function.Surjective w) (h : (w.comap (algebraMap k E)).IsEquiv v)
    (σ : E ≃ₐ[k] E) (x : E) : w (σ x) = w x := by
  have hcomp : (w.comap σ.toAlgHom.toRingHom).comap (algebraMap k E) =
      w.comap (algebraMap k E) := by
    apply Valuation.ext
    intro a
    exact congrArg w (σ.commutes a)
  have he := integerValuation_isEquiv_of_comap_isEquiv v hv hH _ w (hcomp ▸ h) h
  have heq := Langlands.Global.AdelicFunctoriality.valuation_eq_of_isEquiv_of_surjective he
    (hw.comp σ.surjective) hw
  exact congrArg (fun z : Valuation E ℤᵐ⁰ => z x) heq

end Langlands.FieldTheory
