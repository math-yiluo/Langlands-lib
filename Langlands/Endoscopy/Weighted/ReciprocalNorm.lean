import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Norm.Basic

/-! # Reading the degree of a norm on the reciprocal chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ReciprocalNorm
open Polynomial Module
open scoped nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type*} [Field k] {T : Type*} [Field T]

/-- The embedding of the polynomial ring in the reciprocal parameter. -/
def opposite (f : k[X] →+* T) : k[X] →+* T := eval₂RingHom (f.comp C) (f X)⁻¹

@[simp] theorem opposite_X (f : k[X] →+* T) : opposite f X = (f X)⁻¹ := by
  simp [opposite]

@[simp] theorem opposite_C (f : k[X] →+* T) (a : k) : opposite f (C a) = f (C a) := by
  simp [opposite]

variable {f : k[X] →+* T} (hf : Function.Injective f)

include hf in
theorem reverse_formula (p : k[X]) :
    opposite f p.reverse * f X ^ p.natDegree = f p := by
  have hx := (map_ne_zero_iff f hf).mpr (X_ne_zero (R := k))
  let := invertibleOfNonzero hx
  have he := eval₂_reverse_mul_pow (f.comp C) (f X) p
  rw [invOf_eq_inv, ← hom_eval₂, eval₂_C_X] at he
  exact he

include hf in
theorem opposite_injective : Function.Injective (opposite f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have hx := (map_ne_zero_iff f hf).mpr (X_ne_zero (R := k))
  let := invertibleOfNonzero (inv_ne_zero hx)
  have he := eval₂_reverse_mul_pow (f.comp C) (f X)⁻¹ p
  rw [invOf_eq_inv, inv_inv] at he
  change _ = opposite f p at he
  rw [hp, ← hom_eval₂, eval₂_C_X] at he
  exact reverse_eq_zero.mp ((map_eq_zero_iff f hf).mp
    ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (inv_ne_zero hx))))

theorem opposite_fraction [Algebra k[X] T] [IsFractionRing k[X] T] :
    letI := (opposite (algebraMap k[X] T)).toAlgebra
    IsFractionRing k[X] T := by
  let j := algebraMap k[X] T
  have hj : Function.Injective j := IsFractionRing.injective k[X] T
  have hs : ∀ z : T, ∃ p q, z = opposite j p / opposite j q := by
    intro z
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) z
    have hx := (map_ne_zero_iff j hj).mpr (X_ne_zero (R := k))
    refine ⟨p.reverse * X ^ q.natDegree, q.reverse * X ^ p.natDegree, ?_⟩
    change j p / j q = _
    rw [← reverse_formula hj p, ← reverse_formula hj q, map_mul, map_mul, map_pow,
      map_pow, opposite_X, inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div_div_comm]
    field_simp
  let := (opposite j).toAlgebra
  have : FaithfulSMul k[X] T := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (opposite_injective hj)
  exact IsFractionRing.of_field _ _ hs

include hf in
theorem degree_of_opposite {p q : k[X]} (hp : p ≠ 0) (hq : q.coeff 0 ≠ 0) {d : ℕ}
    (he : f p = opposite f q * f X ^ d) : p.natDegree = d := by
  have hx := (map_ne_zero_iff f hf).mpr (X_ne_zero (R := k))
  have h : p.reverse * X ^ d = q * X ^ p.natDegree := by
    apply opposite_injective hf
    have hv := (reverse_formula hf p).trans he
    rw [map_mul, map_mul, map_pow, map_pow, opposite_X, inv_pow, inv_pow,
      ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx)]
    exact hv
  have hn := congrArg natTrailingDegree h
  have hq' : q ≠ 0 := by rintro rfl; simp at hq
  rw [natTrailingDegree_mul_X_pow (mt reverse_eq_zero.mp hp), natTrailingDegree_reverse,
    natTrailingDegree_mul_X_pow hq', natTrailingDegree_eq_zero.mpr (.inr hq), zero_add, zero_add] at hn
  exact hn.symm

section Finite
variable {S : Type*} [CommRing S] [Algebra k[X] S]
    [Module.Finite k[X] S] [Module.Free k[X] S]

theorem norm_coeff_zero {y : S} (h : IsCoprime y (algebraMap k[X] S X)) :
    (Algebra.norm k[X] y).coeff 0 ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis k[X] S
  let j := (constantCoeff (R := k)).mapMatrix (m := Module.Free.ChooseBasisIndex k[X] S)
  let a := Algebra.leftMulMatrix b
  have hz : j (a (algebraMap k[X] S X)) = 0 := by
    rw [a.commutes, Algebra.algebraMap_eq_smul_one]
    ext i l
    simp [j, smul_eq_mul]
  obtain ⟨u, v, h⟩ := h
  have hd := congrArg (fun z => j (a z)) h
  simp only [map_mul, map_add, map_one, hz, mul_zero, add_zero] at hd
  have he := congrArg Matrix.det hd
  rw [Matrix.det_mul, Matrix.det_one] at he
  change constantCoeff (Algebra.norm k[X] y) ≠ 0
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
  exact right_ne_zero_of_mul_eq_one he

end Finite

section Chart
variable {A B L : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Field L]
    [Algebra A L] [IsFractionRing A L] [Algebra B L] [IsFractionRing B L]

theorem norm_polynomial [Algebra T L] (a : k[X] →ₐ[k] A) (ha : Function.Injective a)
    (ha' : a.Finite) (j : k[X] →+* T)
    (hj : letI := j.toAlgebra; IsFractionRing k[X] T)
    (he : ∀ z, algebraMap T L (j z) = algebraMap A L (a z)) (x : A) :
    ∃ p : k[X], Algebra.norm T (algebraMap A L x) = j p ∧
      (x ≠ 0 → p ≠ 0 ∧ finrank k (A ⧸ Ideal.span {x}) = p.natDegree) ∧
      (IsCoprime x (a X) → p.coeff 0 ≠ 0) := by
  let := a.toRingHom.toAlgebra
  let := j.toAlgebra
  let := ((algebraMap A L).comp a.toRingHom).toAlgebra
  have : IsFractionRing k[X] T := hj
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun z => (a.commutes z).symm
  have : IsScalarTower k[X] A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k[X] T L := IsScalarTower.of_algebraMap_eq fun z => (he z).symm
  have : Module.Finite k[X] A := ha'
  have : IsTorsionFree k[X] A := isTorsionFree_iff_algebraMap_injective.mpr ha
  refine ⟨Algebra.norm k[X] x, Algebra.norm_localization k[X] k[X]⁰ x, fun hx => ?_,
    fun h => norm_coeff_zero h⟩
  exact ⟨Algebra.norm_ne_zero_iff.mpr hx,
    finrank_quotient_span_eq_natDegree_norm (Module.Free.chooseBasis k[X] A) hx⟩

/-- For a section of degree `m` on the parameter line, pulled back to two
finite charts in a common function field, nonvanishing above infinity gives
the full colength in the first chart. -/
theorem colength (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L]
    [Algebra B L] [IsFractionRing B L] (a : k[X] →ₐ[k] A) (b : k[X] →ₐ[k] B)
    (ha : Function.Injective a) (hb : Function.Injective b) (ha' : a.Finite) (hb' : b.Finite)
    (hc : ∀ z, algebraMap A L (a (C z)) = algebraMap B L (b (C z)))
    (ht : algebraMap A L (a X) * algebraMap B L (b X) = 1)
    {x : A} {y : B} {m : ℕ} (hx : x ≠ 0) (hy : IsCoprime y (b X))
    (h : algebraMap A L x = algebraMap B L y * algebraMap A L (a X) ^ m) :
    finrank k (A ⧸ Ideal.span {x}) = m * finrank k (A ⧸ Ideal.span {a X}) := by
  let K := FractionRing k[X]
  let j := algebraMap k[X] K
  have hf : @IsFractionRing k[X] _ K _ (algebraMap k[X] K).toAlgebra := by
    rw [toAlgebra_algebraMap]
    infer_instance
  have hj : Function.Injective j := IsFractionRing.injective k[X] K
  have hi : Function.Injective ((algebraMap A L).comp a.toRingHom) :=
    (IsFractionRing.injective A L).comp ha
  let i : K →+* L := IsFractionRing.lift hi
  let := i.toAlgebra
  have he (z) : algebraMap K L (j z) = algebraMap A L (a z) :=
    IsFractionRing.lift_algebraMap hi z
  have he' (z) : algebraMap K L (opposite j z) = algebraMap B L (b z) := by
    suffices (algebraMap K L).comp (opposite j) = (algebraMap B L).comp b.toRingHom from
      DFunLike.congr_fun this z
    ext w
    · simp only [RingHom.comp_apply, opposite_C, he, AlgHom.toRingHom_eq_coe]
      exact hc w
    · rw [RingHom.comp_apply, opposite_X, map_inv₀, he]
      exact inv_eq_of_mul_eq_one_right ht
  obtain ⟨p, hp, hp', _⟩ := norm_polynomial a ha ha' j hf he x
  obtain ⟨q, hq, _, hq'⟩ := norm_polynomial b hb hb' (opposite j) opposite_fraction he' y
  obtain ⟨r, hr, hr', _⟩ := norm_polynomial a ha ha' j hf he (a X)
  have hr0 : a X ≠ 0 := (map_ne_zero_iff a ha).mpr X_ne_zero
  have hrx : r = X ^ finrank K L := by
    apply hj
    rw [← hr, ← he, Algebra.norm_algebraMap, map_pow]
  rw [(hp' hx).2, (hr' hr0).2, hrx, natDegree_X_pow]
  apply degree_of_opposite hj (hp' hx).1 (hq' hy)
  rw [← hp, h, map_mul, hq, map_pow, hr, hrx, map_pow, ← pow_mul, Nat.mul_comm]

end Chart
end Langlands.Endoscopy.Weighted.ReciprocalNorm
