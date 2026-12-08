import Langlands.AbelianScheme.Tate.TwistRankProof
import Langlands.AbelianScheme.Tate.TwistRationalPrime
import Langlands.FieldTheory.ClosureTransport
import Mathlib.AlgebraicGeometry.Spec

/-! # Normalizing an actual prime Tate twist by a positive rational scalar -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u

namespace Langlands.TateTwist

variable (p : ℕ) [Fact p.Prime]

/-- An integral trivialization of the prime twist on the global sections
of an algebraically closed characteristic-zero geometric point. -/
def geometricPrimeTwistTrivialization (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] :
    ℤ_[p] ≃ₗ[ℤ_[p]] Integral Γ(Spec (.of Ω), ⊤) p := by
  let F := Γ(Spec (.of Ω), ⊤)
  let e : F ≃+* Ω := (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv
  letI : Field F := (e.toMulEquiv.isField (Field.toIsField Ω)).toField
  letI : IsAlgClosed F := Langlands.FieldTheory.isAlgClosed_of_ringEquiv F e.symm
  have hp : (p : F) ≠ 0 := by
    intro h
    apply (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : Ω) ≠ 0)
    rw [← map_natCast e, h, map_zero]
  exact Classical.choice (integralRankOne F p inferInstance hp)

variable {R : Type u} [CommRing R] (b : ℤ_[p] ≃ₗ[ℤ_[p]] Integral R p)

/-- Extend an integral trivialization to the prime-adic field. -/
def primeTwistTrivialization : ℚ_[p] ≃ₗ[ℚ_[p]] Rational R p :=
  (TensorProduct.AlgebraTensorModule.rid ℤ_[p] ℚ_[p] ℚ_[p]).symm.trans
    (b.baseChange ℤ_[p] ℚ_[p] ℤ_[p] (Integral R p))

@[simp] theorem primeTwistTrivialization_algebraMap (a : ℤ_[p]) :
    primeTwistTrivialization p b (algebraMap ℤ_[p] ℚ_[p] a) = toRational R p (b a) := by
  change ((algebraMap ℤ_[p] ℚ_[p] a) ⊗ₜ[ℤ_[p]] b 1) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] b a
  rw [← mul_one (algebraMap ℤ_[p] ℚ_[p] a), ← Algebra.smul_def, TensorProduct.smul_tmul]
  congr 1
  simpa only [smul_eq_mul, mul_one] using (b.map_smul a (1 : ℤ_[p])).symm

theorem mem_primeTwist_integralImage_iff (y : Rational R p) :
    y ∈ LinearMap.range (toRational R p) ↔
      (primeTwistTrivialization p b).symm y ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
  let e := primeTwistTrivialization p b
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨b.symm z, e.injective ?_⟩
    rw [e.apply_symm_apply]
    change primeTwistTrivialization p b (algebraMap ℤ_[p] ℚ_[p] (b.symm z)) = _
    rw [primeTwistTrivialization_algebraMap, b.apply_symm_apply]
  · rintro ⟨a, ha⟩
    refine ⟨b a, ?_⟩
    rw [← primeTwistTrivialization_algebraMap p b, ha, LinearEquiv.apply_symm_apply]

variable (t : ℚ_[p] ≃ₗ[ℚ_[p]] Rational R p)

/-- The positive rational prime power that gives the integral lattice to
the trivialization when the latter is scaled by this factor. -/
def primeTwistNormalization : ℚ :=
  (p : ℚ) ^ (-((primeTwistTrivialization p b).symm (t 1)).valuation)

theorem primeTwistNormalization_pos : 0 < primeTwistNormalization p b t :=
  zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

/-- With the positive rational normalization, a trivialized value lies
in the integral twist image exactly when its input is integral. -/
theorem primeTwistNormalization_mem_iff (x : ℚ_[p]) :
    primeTwistNormalization p b t • t x ∈ LinearMap.range (toRational R p) ↔
      x ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
  let e := primeTwistTrivialization p b
  let c := e.symm (t 1)
  let q := primeTwistNormalization p b t
  have hc : c ≠ 0 := by
    intro hc
    exact one_ne_zero ((t.trans e.symm).injective (hc.trans (map_zero (t.trans e.symm)).symm))
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hq : (q : ℚ_[p]) = (p : ℚ_[p]) ^ (-c.valuation) := by
    change ((primeTwistNormalization p b t : ℚ) : ℚ_[p]) = _
    unfold primeTwistNormalization
    push_cast
    rfl
  have hn : ‖(q : ℚ_[p]) * c‖ = 1 := by
    rw [hq, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero (zpow_ne_zero _ hp) hc),
      Padic.valuation_mul (zpow_ne_zero _ hp) hc]
    simp
  have hcoord : e.symm (t x) = c * x := by
    have he := (t.trans e.symm).map_smul x (1 : ℚ_[p])
    rw [mul_comm c x]
    simpa only [LinearEquiv.trans_apply, smul_eq_mul, mul_one, c] using he
  have hrange (y : ℚ_[p]) : y ∈ (algebraMap ℤ_[p] ℚ_[p]).range ↔ ‖y‖ ≤ 1 :=
    ⟨by rintro ⟨a, rfl⟩; exact a.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  rw [mem_primeTwist_integralImage_iff p b, hrange, hrange]
  change ‖e.symm (q • t x)‖ ≤ 1 ↔ _
  rw [← algebraMap_smul ℚ_[p] q (t x), LinearEquiv.map_smul, hcoord]
  change ‖(q : ℚ_[p]) * (c * x)‖ ≤ 1 ↔ ‖x‖ ≤ 1
  rw [← mul_assoc, norm_mul, hn, one_mul]

end Langlands.TateTwist
