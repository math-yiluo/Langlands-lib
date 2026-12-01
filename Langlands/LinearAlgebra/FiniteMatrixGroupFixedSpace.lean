import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Polynomial.RingDivision

noncomputable section

open Polynomial Module

namespace Langlands.FiniteMatrixGroup

section Charpoly

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The characteristic polynomial of the scalar endomorphism `c • 1` is `(X - c) ^ dim V`. -/
theorem charpoly_smul_one (c : k) :
    (c • (1 : Module.End k V)).charpoly = (X - C c) ^ finrank k V := by
  have h := LinearMap.charpoly_sub_smul (c • (1 : Module.End k V)) c
  rw [sub_self, LinearMap.charpoly_zero] at h
  have h2 := congrArg (fun p : k[X] ↦ p.comp (X - C c)) h
  simp only [Polynomial.comp_assoc, X_pow_comp] at h2
  rw [h2]
  simp

/-- An endomorphism `f` with `f ∘ f = c • f` for a nonzero scalar `c` acts by `c` on its range
and by `0` on its kernel, which are complementary: its characteristic polynomial is
`(X - c) ^ dim (range f) * X ^ dim (ker f)`. -/
theorem charpoly_eq_of_mul_self_eq_smul (f : Module.End k V) {c : k} (hc : c ≠ 0)
    (hf : f * f = c • f) :
    f.charpoly = (X - C c) ^ finrank k (LinearMap.range f) * X ^ finrank k (LinearMap.ker f) := by
  have hP : IsIdempotentElem (c⁻¹ • f) := by
    unfold IsIdempotentElem
    rw [smul_mul_smul_comm, hf, smul_smul]
    congr 1
    field_simp
  have hrange : LinearMap.range (c⁻¹ • f) = LinearMap.range f :=
    LinearMap.range_smul f c⁻¹ (inv_ne_zero hc)
  have hker : LinearMap.ker (c⁻¹ • f) = LinearMap.ker f :=
    LinearMap.ker_smul f c⁻¹ (inv_ne_zero hc)
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    have := LinearMap.IsIdempotentElem.isCompl hP
    rwa [hrange, hker] at this
  have h1 : ∀ x ∈ LinearMap.range f, f x ∈ LinearMap.range f :=
    fun x _ ↦ LinearMap.mem_range_self f x
  have h0 : ∀ x ∈ LinearMap.ker f, f x ∈ LinearMap.ker f := fun x hx ↦ by
    rw [LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _
  have hF1 : f.restrict h1 = c • 1 := by
    ext ⟨x, y, rfl⟩
    simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_smul]
    rw [← Module.End.mul_apply, hf, LinearMap.smul_apply]
  have hF0 : f.restrict h0 = 0 := by
    ext ⟨x, hx⟩
    simpa using hx
  let e := Submodule.prodEquivOfIsCompl _ _ hcompl
  let b := (Module.Free.chooseBasis k (LinearMap.range f)).prod
    (Module.Free.chooseBasis k (LinearMap.ker f))
  have hψ : (f.restrict h1).prodMap (f.restrict h0) = e.symm.conj f := by
    apply b.ext
    simp only [Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, LinearMap.prodMap_apply,
      LinearEquiv.conj_apply, LinearEquiv.symm_symm, Submodule.coe_prodEquivOfIsCompl,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coprod_apply,
      Submodule.coe_subtype, map_add, Sum.forall, Sum.elim_inl, map_zero,
      ZeroMemClass.coe_zero, add_zero, LinearEquiv.eq_symm_apply, and_self,
      Submodule.coe_prodEquivOfIsCompl', LinearMap.coe_restrict_apply, implies_true,
      Sum.elim_inr, zero_add, e, b]
  rw [← e.symm.charpoly_conj f, ← hψ, LinearMap.charpoly_prodMap, hF1, hF0,
    LinearMap.charpoly_zero, charpoly_smul_one]

end Charpoly

section MatrixGroup

open Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The vectors of `n → k` fixed by the images under `ψ : R →+* k` of the matrices of a group
`S` of invertible matrices over `R`. -/
def fixedSpace {k : Type*} [Field k] (ψ : R →+* k) (S : Subgroup (Matrix n n R)ˣ) :
    Submodule k (n → k) where
  carrier := {x | ∀ s ∈ S, ((s : Matrix n n R).map ψ) *ᵥ x = x}
  add_mem' {x y} hx hy s hs := by rw [Matrix.mulVec_add, hx s hs, hy s hs]
  zero_mem' s _ := Matrix.mulVec_zero _
  smul_mem' c x hx s hs := by rw [Matrix.mulVec_smul, hx s hs]

theorem mem_fixedSpace {k : Type*} [Field k] (ψ : R →+* k) (S : Subgroup (Matrix n n R)ˣ)
    (x : n → k) : x ∈ fixedSpace ψ S ↔ ∀ s ∈ S, ((s : Matrix n n R).map ψ) *ᵥ x = x :=
  Iff.rfl

/-- The sum of the matrices of a finite group `S` of invertible matrices. -/
def groupSum (S : Subgroup (Matrix n n R)ˣ) [Finite S] : Matrix n n R :=
  letI := Fintype.ofFinite S
  ∑ s : S, ((s : (Matrix n n R)ˣ) : Matrix n n R)

theorem mul_groupSum (S : Subgroup (Matrix n n R)ˣ) [Finite S] {s : (Matrix n n R)ˣ}
    (hs : s ∈ S) : (s : Matrix n n R) * groupSum S = groupSum S := by
  let := Fintype.ofFinite S
  rw [groupSum, Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨s, hs⟩ : S)) _ _ fun t ↦ by simp

theorem groupSum_mul_self (S : Subgroup (Matrix n n R)ˣ) [Finite S] :
    groupSum S * groupSum S = (Nat.card S : R) • groupSum S := by
  let := Fintype.ofFinite S
  calc groupSum S * groupSum S = (∑ t : S, ((t : (Matrix n n R)ˣ) : Matrix n n R)) * groupSum S :=
        rfl
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_congr rfl fun t _ ↦ mul_groupSum S t.2, Finset.sum_const,
        Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]

variable {k : Type*} [Field k]

/-- If the order of `S` is invertible in `k`, the fixed space of `S` over `k` is the range of the
image of the sum of the elements of `S`. -/
theorem fixedSpace_eq_range (ψ : R →+* k) (S : Subgroup (Matrix n n R)ˣ) [Finite S]
    (hS : (Nat.card S : k) ≠ 0) :
    fixedSpace ψ S = LinearMap.range (Matrix.toLin' ((groupSum S).map ψ)) := by
  let := Fintype.ofFinite S
  ext x
  rw [mem_fixedSpace, LinearMap.mem_range]
  constructor
  · intro hx
    refine ⟨(Nat.card S : k)⁻¹ • x, ?_⟩
    have hsum : (groupSum S).map ψ *ᵥ x = (Nat.card S : k) • x := by
      rw [groupSum, ← RingHom.mapMatrix_apply, map_sum, Matrix.sum_mulVec]
      simp only [RingHom.mapMatrix_apply]
      rw [Finset.sum_congr rfl fun (t : S) _ ↦ hx _ t.2, Finset.sum_const, Finset.card_univ,
        Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
    rw [Matrix.toLin'_apply, Matrix.mulVec_smul, hsum, smul_smul, inv_mul_cancel₀ hS, one_smul]
  · rintro ⟨y, rfl⟩ s hs
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, mul_groupSum S hs]

/-- If the order of `S` is invertible in `k`, the characteristic polynomial of the image of the
sum of the elements of `S` is `(X - |S|) ^ r * X ^ d`, where `r` is the dimension of the fixed
space of `S` over `k`. -/
theorem charpoly_groupSum_map (ψ : R →+* k) (S : Subgroup (Matrix n n R)ˣ) [Finite S]
    (hS : (Nat.card S : k) ≠ 0) :
    ∃ d : ℕ, ((groupSum S).charpoly).map ψ =
      (X - C (Nat.card S : k)) ^ finrank k (fixedSpace ψ S) * X ^ d := by
  refine ⟨finrank k (LinearMap.ker (Matrix.toLin' ((groupSum S).map ψ))), ?_⟩
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_toLin', fixedSpace_eq_range ψ S hS]
  refine charpoly_eq_of_mul_self_eq_smul _ hS ?_
  rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.map_mul, groupSum_mul_self,
    Matrix.map_smul' _ _ _ (map_mul ψ), ← map_smul]
  simp

/-- **Fixed spaces of a finite matrix group in two specializations.** Let `S` be a finite group of
invertible matrices over a commutative ring `R`, and `ψ₁ : R →+* k₁`, `ψ₂ : R →+* k₂` ring
homomorphisms to fields in which the order of `S` is nonzero, with `ψ₁` injective. Then the
subspaces of `k₁ⁿ` and of `k₂ⁿ` fixed by the images of `S` have the same dimension. -/
theorem finrank_fixedSpace_eq {k₁ k₂ : Type*} [Field k₁] [Field k₂] (ψ₁ : R →+* k₁)
    (ψ₂ : R →+* k₂) (hψ₁ : Function.Injective ψ₁) (S : Subgroup (Matrix n n R)ˣ) [Finite S]
    (hS₁ : (Nat.card S : k₁) ≠ 0) (hS₂ : (Nat.card S : k₂) ≠ 0) :
    finrank k₁ (fixedSpace ψ₁ S) = finrank k₂ (fixedSpace ψ₂ S) := by
  obtain ⟨d₁, h₁⟩ := charpoly_groupSum_map ψ₁ S hS₁
  obtain ⟨d₂, h₂⟩ := charpoly_groupSum_map ψ₂ S hS₂
  have hR : (groupSum S).charpoly =
      (X - C (Nat.card S : R)) ^ finrank k₁ (fixedSpace ψ₁ S) * X ^ d₁ := by
    apply Polynomial.map_injective ψ₁ hψ₁
    rw [h₁]
    simp
  rw [hR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, map_natCast] at h₂
  have key : ∀ a b : ℕ, ((X - C (Nat.card S : k₂)) ^ a * X ^ b).rootMultiplicity
      (Nat.card S : k₂) = a := by
    intro a b
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ X_ne_zero)), rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero (by simp [hS₂]), add_zero]
  have := congrArg (fun p : k₂[X] ↦ p.rootMultiplicity (Nat.card S : k₂)) h₂
  rwa [key, key] at this

end MatrixGroup

end Langlands.FiniteMatrixGroup
