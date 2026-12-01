import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Artinian.Module

/-! # Characteristic polynomials along invariant decompositions -/

noncomputable section

namespace Langlands.BaseChange.CompactCharacterBound

open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The characteristic polynomial of an endomorphism preserving both summands of a direct sum
decomposition is the product of the characteristic polynomials of its restrictions. -/
theorem charpoly_eq_mul_restrict {N R : Submodule K V} (hNR : IsCompl N R) (f : Module.End K V)
    (hN : ∀ x ∈ N, f x ∈ N) (hR : ∀ x ∈ R, f x ∈ R) :
    f.charpoly = (f.restrict hN).charpoly * (f.restrict hR).charpoly := by
  let e := Submodule.prodEquivOfIsCompl N R hNR
  have hconj : e.conj ((f.restrict hN).prodMap (f.restrict hR)) = f := by
    ext a
    obtain ⟨⟨b, w⟩, rfl⟩ := e.surjective a
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change ((f.restrict hN b : N) : V) + ((f.restrict hR w : R) : V) = f ((b : V) + (w : V))
    rw [map_add]
    rfl
  calc f.charpoly = (e.conj ((f.restrict hN).prodMap (f.restrict hR))).charpoly := by rw [hconj]
    _ = _ := by rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]

/-- The constant coefficient of the characteristic polynomial is the signed determinant. -/
theorem charpoly_coeff_zero_eq_sign_det (f : Module.End K V) :
    f.charpoly.coeff 0 = (-1) ^ finrank K V * LinearMap.det f := by
  rw [LinearMap.det_eq_sign_charpoly_coeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

omit [FiniteDimensional K V] in
/-- An endomorphism commuting with `A` preserves the kernel and the range of each power of `A`. -/
theorem mapsTo_ker_range_pow_of_commute {A T : Module.End K V} (h : Commute A T) (m : ℕ) :
    (∀ x ∈ LinearMap.ker (A ^ m), T x ∈ LinearMap.ker (A ^ m)) ∧
      (∀ x ∈ LinearMap.range (A ^ m), T x ∈ LinearMap.range (A ^ m)) := by
  have hTm : Commute (A ^ m) T := h.pow_left m
  constructor
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← Module.End.mul_apply, hTm.eq, Module.End.mul_apply, hx, map_zero]
  · rintro x ⟨y, rfl⟩
    exact ⟨T y, by rw [← Module.End.mul_apply, ← Module.End.mul_apply, hTm.eq]⟩

/-- **Coefficients of a product of commuting endomorphisms.** Let `A` and `Φ` be commuting
endomorphisms of a finite-dimensional space. In every degree up to the multiplicity of the
eigenvalue `0` of `A`, the coefficient of `det(t - AΦ)` is the corresponding coefficient of
`det(t - A)` times the determinant of `Φ` on the Fitting complement `R` of `A`, the range of a
large power of `A`. Moreover that multiplicity does not decrease from `A` to `AΦ`. -/
theorem charpoly_mul_coeff_of_commute (A Φ : Module.End K V) (h : Commute A Φ) :
    ∃ (R : Submodule K V) (hR : ∀ x ∈ R, Φ x ∈ R),
      A.charpoly.natTrailingDegree ≤ (A * Φ).charpoly.natTrailingDegree ∧
      ∀ k ≤ A.charpoly.natTrailingDegree,
        (A * Φ).charpoly.coeff k = A.charpoly.coeff k * LinearMap.det (Φ.restrict hR) := by
  obtain ⟨m, hcompl, hm⟩ :=
    (A.eventually_isCompl_ker_pow_range_pow.and (Filter.eventually_ge_atTop 1)).exists
  have hAΦ : Commute A (A * Φ) := (Commute.refl A).mul_right h
  obtain ⟨hAN, hAR⟩ := mapsTo_ker_range_pow_of_commute (Commute.refl A) m
  obtain ⟨hΦN, hΦR⟩ := mapsTo_ker_range_pow_of_commute h m
  obtain ⟨hBN, hBR⟩ := mapsTo_ker_range_pow_of_commute hAΦ m
  refine ⟨LinearMap.range (A ^ m), hΦR, ?_⟩
  have hsplitA := charpoly_eq_mul_restrict hcompl A hAN hAR
  have hsplitB := charpoly_eq_mul_restrict hcompl (A * Φ) hBN hBR
  -- the restrictions to `N` are nilpotent
  have hnilA : IsNilpotent (A.restrict hAN) := by
    refine ⟨m, ?_⟩
    ext x
    rw [Module.End.pow_restrict]
    exact x.prop
  have hnilB : IsNilpotent ((A * Φ).restrict hBN) := by
    refine ⟨m, ?_⟩
    ext x
    rw [Module.End.pow_restrict]
    change ((A * Φ) ^ m) (x : V) = 0
    have hx : (A ^ m) (x : V) = 0 := x.prop
    rw [h.mul_pow, (h.pow_pow m m).eq, Module.End.mul_apply, hx, map_zero]
  rw [IsNilpotent.charpoly_eq_X_pow_finrank hnilA] at hsplitA
  rw [IsNilpotent.charpoly_eq_X_pow_finrank hnilB] at hsplitB
  -- the restriction of `A` to `R` is injective
  have hinj : ∀ x : LinearMap.range (A ^ m), A.restrict hAR x = 0 → x = 0 := by
    intro x hx
    have hx' : A (x : V) = 0 := congrArg Subtype.val hx
    have hxN : (x : V) ∈ LinearMap.ker (A ^ m) := by
      have hpow : A ^ m = A ^ (m - 1) * A := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [LinearMap.mem_ker, LinearMap.congr_fun hpow, Module.End.mul_apply, hx', map_zero]
    exact Subtype.ext ((Submodule.disjoint_def.mp hcompl.disjoint) _ hxN x.prop)
  have hP0 : (A.restrict hAR).charpoly.coeff 0 ≠ 0 := by
    have := ((LinearMap.not_hasEigenvalue_zero_tfae (A.restrict hAR)).out 3 6).mpr hinj
    simpa [Polynomial.constantCoeff_apply] using this
  have hPne : (A.restrict hAR).charpoly ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hQne : ((A * Φ).restrict hBR).charpoly ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hXne : (X : K[X]) ^ finrank K (LinearMap.ker (A ^ m)) ≠ 0 := pow_ne_zero _ X_ne_zero
  have htrA : A.charpoly.natTrailingDegree = finrank K (LinearMap.ker (A ^ m)) := by
    rw [hsplitA, natTrailingDegree_mul hXne hPne, natTrailingDegree_X_pow,
      natTrailingDegree_eq_zero.mpr (Or.inr hP0), add_zero]
  have hrestrict : (A * Φ).restrict hBR = A.restrict hAR * Φ.restrict hΦR := by
    ext x
    rfl
  refine ⟨?_, ?_⟩
  · rw [htrA, hsplitB, natTrailingDegree_mul hXne hQne, natTrailingDegree_X_pow]
    exact Nat.le_add_right _ _
  · intro k hk
    rw [htrA] at hk
    rw [hsplitA, hsplitB, coeff_X_pow_mul', coeff_X_pow_mul']
    rcases hk.lt_or_eq with hlt | rfl
    · simp [not_le.mpr hlt]
    · simp only [le_refl, ite_true, Nat.sub_self]
      rw [hrestrict, charpoly_coeff_zero_eq_sign_det, charpoly_coeff_zero_eq_sign_det,
        map_mul, mul_assoc]

end Langlands.BaseChange.CompactCharacterBound
