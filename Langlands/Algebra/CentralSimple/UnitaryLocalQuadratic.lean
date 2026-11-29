import Langlands.Algebra.CentralSimple.UnitaryTraceForm
import Langlands.GroupScheme.Examples.SU3RootParametersQuadratic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Scalar extension of a separable quadratic extension: the split and field cases -/

noncomputable section

set_option linter.unusedSectionVars false

open scoped TensorProduct
open Module

namespace Langlands.CentralSimple.UnitaryLocalQuadratic

open Langlands.GroupScheme.SU3Root Langlands.Shimura
open Langlands.CentralSimple.UnitaryTraceForm

universe u v

variable (F : Type u) (E : Type u) [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero F]

local instance quadraticFiniteDimensional : FiniteDimensional F E :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)

/-- The conjugation of `E/F` as an algebra involution. -/
def conj : AlgebraInvolution F E :=
  involutionOfAlgEquiv (conjugation F E) (conjugation_involutive F E)

@[simp] theorem conj_apply (x : E) : conj F E x = conjugation F E x := rfl

theorem exists_skew : ∃ δ : E, δ ≠ 0 ∧ conjugation F E δ = -δ := by
  obtain ⟨y, hy⟩ : ∃ y : E, conjugation F E y ≠ y := by
    by_contra h
    push Not at h
    exact conjugation_ne_one F E (AlgEquiv.ext h)
  refine ⟨y - conjugation F E y, sub_ne_zero.2 (Ne.symm hy), ?_⟩
  rw [map_sub, conjugation_involutive F E y, neg_sub]

/-- A nonzero element `δ` of `E` with `conj δ = -δ`. -/
def skew : E := (exists_skew F E).choose

theorem skew_ne_zero : skew F E ≠ 0 := (exists_skew F E).choose_spec.1

theorem conjugation_skew : conjugation F E (skew F E) = -skew F E :=
  (exists_skew F E).choose_spec.2

/-- The square `Δ = δ²`, an element of `F`. -/
def skewSq : F := Algebra.trace F E (skew F E ^ 2) / 2

theorem algebraMap_skewSq : algebraMap F E (skewSq F E) = skew F E ^ 2 := by
  have h := algebraMap_trace F E (skew F E ^ 2)
  have hc : conjugation F E (skew F E ^ 2) = skew F E ^ 2 := by
    rw [map_pow, conjugation_skew, neg_sq]
  rw [hc] at h
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  rw [skewSq, map_div₀, h, map_ofNat]
  field_simp
  ring

theorem skewSq_ne_zero : skewSq F E ≠ 0 := by
  intro h
  have h' := algebraMap_skewSq F E
  rw [h, map_zero] at h'
  exact skew_ne_zero F E (pow_eq_zero_iff (n := 2) (by decide) |>.1 h'.symm)

theorem linearIndependent_one_skew : LinearIndependent F ![(1 : E), skew F E] := by
  rw [LinearIndependent.pair_iff' one_ne_zero]
  intro a ha
  rw [Algebra.smul_def, mul_one] at ha
  have h1 : conjugation F E (skew F E) = skew F E := by rw [← ha, AlgEquiv.commutes]
  rw [conjugation_skew] at h1
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h2 : (2 : E) * skew F E = 0 := by linear_combination -h1
  exact skew_ne_zero F E ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The basis `1, δ` of `E` over `F`. -/
def skewBasis : Basis (Fin 2) F E :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_one_skew F E)
    (by rw [Fintype.card_fin, Algebra.IsQuadraticExtension.finrank_eq_two])

@[simp] theorem skewBasis_zero : skewBasis F E 0 = 1 := by
  simp [skewBasis]

@[simp] theorem skewBasis_one : skewBasis F E 1 = skew F E := by
  simp [skewBasis]

section Local

variable (K : Type v) [Field K] [Algebra F K]

/-- The conjugation extended to `K ⊗[F] E`. -/
def localConj : AlgebraInvolution K (K ⊗[F] E) := (conj F E).baseChange K

@[simp] theorem localConj_tmul (k : K) (y : E) :
    localConj F E K (k ⊗ₜ y) = k ⊗ₜ conjugation F E y := rfl

/-- The element `1 ⊗ δ` of `K ⊗[F] E`. -/
def localSkew : K ⊗[F] E := 1 ⊗ₜ skew F E

theorem localSkew_sq :
    localSkew F E K ^ 2 = algebraMap K (K ⊗[F] E) (algebraMap F K (skewSq F E)) := by
  rw [localSkew, pow_two, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_two,
    ← algebraMap_skewSq, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one (A := K), ← TensorProduct.smul_tmul]
  congr 1
  rw [Algebra.smul_def, smul_eq_mul]

theorem localConj_localSkew : localConj F E K (localSkew F E K) = -localSkew F E K := by
  rw [localSkew, localConj_tmul, conjugation_skew, TensorProduct.tmul_neg]

theorem eq_coords (z : K ⊗[F] E) :
    ∃ a b : K, z = algebraMap K (K ⊗[F] E) a + algebraMap K (K ⊗[F] E) b * localSkew F E K := by
  let bK := Algebra.TensorProduct.basis K (skewBasis F E)
  refine ⟨bK.repr z 0, bK.repr z 1, ?_⟩
  conv_lhs => rw [← bK.sum_repr z]
  simp only [Fin.sum_univ_two, bK, Algebra.TensorProduct.basis_apply, skewBasis_zero,
    skewBasis_one, Algebra.smul_def, localSkew, ← Algebra.TensorProduct.one_def, mul_one]

/-- If `Δ` is not a square in `K`, then `K ⊗[F] E` is a field. -/
theorem isField_of_not_isSquare (h : ¬ IsSquare (algebraMap F K (skewSq F E))) :
    IsField (K ⊗[F] E) := by
  refine ⟨⟨0, 1, ?_⟩, mul_comm, fun {z} hz => ?_⟩
  · exact zero_ne_one
  obtain ⟨a, b, rfl⟩ := eq_coords F E K z
  set Δ := algebraMap F K (skewSq F E)
  set x := localSkew F E K
  have hN : a ^ 2 - Δ * b ^ 2 ≠ 0 := by
    intro hN
    by_cases hb : b = 0
    · apply hz
      have ha : a = 0 := by rw [hb] at hN; simpa using hN
      simp [ha, hb]
    · exact h ⟨a / b, by field_simp; linear_combination -hN⟩
  refine ⟨algebraMap K _ (a ^ 2 - Δ * b ^ 2)⁻¹ * (algebraMap K _ a - algebraMap K _ b * x), ?_⟩
  have hx2 : x * x = algebraMap K _ Δ := by rw [← pow_two]; exact localSkew_sq F E K
  calc (algebraMap K _ a + algebraMap K _ b * x) *
        (algebraMap K _ (a ^ 2 - Δ * b ^ 2)⁻¹ * (algebraMap K _ a - algebraMap K _ b * x))
      = algebraMap K _ (a ^ 2 - Δ * b ^ 2)⁻¹ *
          (algebraMap K _ (a ^ 2) - algebraMap K _ (b ^ 2) * (x * x)) := by
        simp only [map_pow]; ring
    _ = algebraMap K _ ((a ^ 2 - Δ * b ^ 2)⁻¹ * (a ^ 2 - Δ * b ^ 2)) := by
        rw [hx2]
        simp only [map_mul, map_sub, map_pow]
        ring
    _ = 1 := by rw [inv_mul_cancel₀ hN, map_one]

section Split

variable {K} {r : K} (hr : r ^ 2 = algebraMap F K (skewSq F E))

/-- The idempotent `(1 + δ / r) / 2` when `Δ = r²`. -/
def splitIdempotent (r : K) : K ⊗[F] E :=
  algebraMap K _ (1 / 2) * (1 + algebraMap K _ r⁻¹ * localSkew F E K)

include hr in
theorem r_ne_zero : r ≠ 0 := by
  intro h
  rw [h, zero_pow two_ne_zero] at hr
  exact skewSq_ne_zero F E ((algebraMap F K).injective (by rw [← hr, map_zero]))

include hr in
theorem localSkew_mul_self : localSkew F E K * localSkew F E K = algebraMap K _ (r ^ 2) := by
  rw [← pow_two, localSkew_sq, hr]

include hr in
theorem splitIdempotent_mul_localSkew :
    splitIdempotent F E r * localSkew F E K = algebraMap K _ r * splitIdempotent F E r := by
  have hr0 := r_ne_zero F E hr
  have hxx := localSkew_mul_self F E hr
  simp only [splitIdempotent]
  calc algebraMap K _ (1 / 2) * (1 + algebraMap K _ r⁻¹ * localSkew F E K) * localSkew F E K
      = algebraMap K _ (1 / 2) * (localSkew F E K + algebraMap K _ r⁻¹ *
          (localSkew F E K * localSkew F E K)) := by ring
    _ = algebraMap K _ (1 / 2) * (localSkew F E K + algebraMap K _ (r⁻¹ * r ^ 2)) := by
        rw [hxx, map_mul]
    _ = algebraMap K _ (1 / 2) * (localSkew F E K + algebraMap K _ r) := by
        congr 3
        field_simp
    _ = algebraMap K _ r * (algebraMap K _ (1 / 2) *
          (1 + algebraMap K _ r⁻¹ * localSkew F E K)) := by
        have : algebraMap K (K ⊗[F] E) r * algebraMap K _ r⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hr0, map_one]
        linear_combination (-(algebraMap K (K ⊗[F] E) (1 / 2) * localSkew F E K)) * this

include hr in
theorem splitIdempotent_mul (z : K ⊗[F] E) :
    ∃ s : K, splitIdempotent F E r * z = algebraMap K _ s * splitIdempotent F E r := by
  obtain ⟨a, b, rfl⟩ := eq_coords F E K z
  refine ⟨a + b * r, ?_⟩
  rw [mul_add, mul_left_comm, splitIdempotent_mul_localSkew F E hr, map_add, map_mul]
  ring

include hr in
theorem splitIdempotent_idem : IsIdempotentElem (splitIdempotent F E r) := by
  have hr0 := r_ne_zero F E hr
  have hxe : localSkew F E K * splitIdempotent F E r =
      algebraMap K _ r * splitIdempotent F E r := by
    rw [mul_comm]; exact splitIdempotent_mul_localSkew F E hr
  change splitIdempotent F E r * splitIdempotent F E r = splitIdempotent F E r
  have h1 : splitIdempotent F E r * splitIdempotent F E r =
      algebraMap K _ (1 / 2) * (splitIdempotent F E r +
        algebraMap K _ r⁻¹ * (localSkew F E K * splitIdempotent F E r)) := by
    conv_lhs => arg 1; rw [splitIdempotent]
    ring
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h2 : algebraMap K (K ⊗[F] E) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap K (K ⊗[F] E)) 2, ← map_mul,
      show (1 / 2 : K) * 2 = 1 by norm_num, map_one]
  rw [h1, hxe, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul, ← two_mul,
    ← mul_assoc, h2, one_mul]

include hr in
theorem localConj_splitIdempotent :
    localConj F E K (splitIdempotent F E r) = 1 - splitIdempotent F E r := by
  rw [splitIdempotent, AlgebraInvolution.apply_mul, AlgebraInvolution.apply_algebraMap,
    AlgebraInvolution.apply_add, AlgebraInvolution.apply_one, AlgebraInvolution.apply_mul,
    AlgebraInvolution.apply_algebraMap, localConj_localSkew]
  have h2 : algebraMap K (K ⊗[F] E) (1 / 2) + algebraMap K _ (1 / 2) = 1 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    rw [← map_add, show (1 / 2 : K) + 1 / 2 = 1 by norm_num, map_one]
  linear_combination h2

end Split

end Local

end Langlands.CentralSimple.UnitaryLocalQuadratic
