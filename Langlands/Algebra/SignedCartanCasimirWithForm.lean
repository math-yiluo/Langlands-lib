import Langlands.Algebra.SignedCartanCasimir
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Signed squares and the Casimir of the complexified form

The scalar extension of the real invariant form gives the same Casimir element
as the signed sum attached to the eigenspaces of the involution.
-/

noncomputable section

universe u

open Module
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.SignedCartanCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

section Signed

variable [FiniteDimensional ℝ L]

open Langlands.Algebra.LieCasimir

/-- The central element is the Casimir of the scalar extension of the given form. -/
def IsComplexCasimir (B : LinearMap.BilinForm ℝ L)
    (z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)) : Prop :=
  z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)) ∧
    ∃ h : (B.baseChange ℂ).Nondegenerate, casimir (B.baseChange ℂ) h = z

/-- Computing in the real basis before scalar extension gives the same central element. -/
theorem isComplexCasimir_image (B : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ L) :
    IsComplexCasimir B (casimirImage B hB b realGenerator) := by
  refine ⟨mem_center_of_commute_real _ (casimirImage_commutes_generator B hB hInv b realGenerator), ?_⟩
  have hm : LinearMap.BilinForm.toMatrix (b.baseChange ℂ) (B.baseChange ℂ) =
      (LinearMap.BilinForm.toMatrix b B).map (algebraMap ℝ ℂ) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Basis.baseChange_apply, Basis.baseChange_apply,
      LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one,
      Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply]
  have hC : (B.baseChange ℂ).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange ℂ), hm,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (algebraMap ℝ ℂ).injective.ne ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB)
  have hd (i : ι) : (B.baseChange ℂ).dualBasis hC (b.baseChange ℂ) i =
      (1 : ℂ) ⊗ₜ[ℝ] (B.dualBasis hB b i) := by
    apply ((B.baseChange ℂ).dualBasis hC (b.baseChange ℂ)).repr.injective
    ext j
    rw [Basis.repr_self, Finsupp.single_apply, LinearMap.BilinForm.dualBasis_repr_apply,
      Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul,
      LinearMap.BilinForm.apply_dualBasis_left]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  refine ⟨hC, ?_⟩
  rw [casimir_eq_sum _ _ (b.baseChange ℂ)]
  simp only [casimirImage, hd, Basis.baseChange_apply, realGenerator_apply]

/-- **Signed Cartan Casimir.** If `B` is a symmetric invariant form on a finite-dimensional real
Lie algebra and `s` is a `B`-preserving linear involution with `B x (s x) > 0` for `x ≠ 0`, then
there is a basis `X` of `L` and a set `J` of indices of `-1` eigenvectors of `s` such that
`∑ i, X i ^ 2 - 2 • ∑ j ∈ J, X j ^ 2` is the central Casimir of the complexification of `B`. -/
theorem exists_signed_casimir_with_form
    (B : LinearMap.BilinForm ℝ L) (hsymm : ∀ x y, B x y = B y x)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (s : L →ₗ[ℝ] L) (hs : ∀ x, s (s x) = x) (hBs : ∀ x y, B (s x) (s y) = B x y)
    (hpos : ∀ x, x ≠ 0 → 0 < B x (s x)) :
    ∃ (n : ℕ) (X : Fin n → L) (J : Finset (Fin n)),
      Submodule.span ℝ (Set.range X) = ⊤ ∧ (∀ j ∈ J, s (X j) = -X j) ∧
      IsComplexCasimir B (∑ i, UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] X i) ^ 2 -
        (2 : ℂ) • ∑ j ∈ J, UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] L)
          ((1 : ℂ) ⊗ₜ[ℝ] X j) ^ 2) := by
  classical
  -- the two eigenspaces
  let P : Submodule ℝ L := LinearMap.ker (s - LinearMap.id)
  let K : Submodule ℝ L := LinearMap.ker (s + LinearMap.id)
  have hP (x : L) : x ∈ P ↔ s x = x := by
    change (s - LinearMap.id : L →ₗ[ℝ] L) x = 0 ↔ _
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have hK (x : L) : x ∈ K ↔ s x = -x := by
    change (s + LinearMap.id : L →ₗ[ℝ] L) x = 0 ↔ _
    rw [LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  have hPK : IsCompl P K := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxP hxK
      have h1 := (hP x).mp hxP
      have h2 := (hK x).mp hxK
      have h3 : (2 : ℝ) • x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        rw [h2, neg_add_cancel]
      exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (2 : ℝ)⁻¹ • (x + s x) + (2 : ℝ)⁻¹ • (x - s x) := by
        rw [← smul_add]
        rw [show x + s x + (x - s x) = (2 : ℝ) • x by rw [two_smul]; abel]
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [hx]
      apply Submodule.add_mem_sup
      · rw [hP, map_smul, map_add, hs, add_comm]
      · rw [hK, map_smul, map_sub, hs, ← smul_neg, neg_sub]
  have hposP : ∀ x ∈ P, x ≠ 0 → 0 < B x x := by
    intro x hx hx0
    have := hpos x hx0
    rwa [(hP x).mp hx] at this
  have hposK : ∀ x ∈ K, x ≠ 0 → 0 < (-B) x x := by
    intro x hx hx0
    have := hpos x hx0
    rw [(hK x).mp hx, LinearMap.BilinForm.neg_right] at this
    simpa using this
  have hsymmK : ∀ x y, (-B) x y = (-B) y x := by
    intro x y
    simp only [LinearMap.neg_apply, hsymm x y]
  obtain ⟨p, bP, hbP⟩ := exists_orthonormal_basis_of_pos B hsymm P hposP
  obtain ⟨k, bK, hbK⟩ := exists_orthonormal_basis_of_pos (-B) hsymmK K hposK
  have horth (x y : L) (hx : x ∈ P) (hy : y ∈ K) : B x y = 0 := by
    have h := hBs x y
    rw [(hP x).mp hx, (hK y).mp hy, LinearMap.BilinForm.neg_right] at h
    have h2 : (2 : ℝ) * B x y = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- the adapted basis
  let e : (P × K) ≃ₗ[ℝ] L := Submodule.prodEquivOfIsCompl P K hPK
  let b0 : Basis (Fin p ⊕ Fin k) ℝ L := (bP.prod bK).map e
  have hb0l (i : Fin p) : b0 (Sum.inl i) = (bP i : L) := by
    simp [b0, e, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hb0r (i : Fin k) : b0 (Sum.inr i) = (bK i : L) := by
    simp [b0, e, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  let b : Basis (Fin (p + k)) ℝ L := b0.reindex finSumFinEquiv
  let J : Finset (Fin (p + k)) := Finset.univ.filter fun i => (finSumFinEquiv.symm i).isRight
  let ε : Fin (p + k) → ℝ := fun i => if i ∈ J then -1 else 1
  have hJ (σ : Fin p ⊕ Fin k) : finSumFinEquiv σ ∈ J ↔ σ.isRight := by
    simp [J]
  have hb (σ : Fin p ⊕ Fin k) : b (finSumFinEquiv σ) = b0 σ := by
    simp only [b, Basis.reindex_apply, Equiv.symm_apply_apply]
  have hpair (i j : Fin (p + k)) : B (b i) (b j) = if i = j then ε i else 0 := by
    obtain ⟨σ, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨τ, rfl⟩ := finSumFinEquiv.surjective j
    simp only [hb, ε, hJ, finSumFinEquiv.injective.eq_iff]
    rcases σ with σ | σ <;> rcases τ with τ | τ
    · rw [hb0l, hb0l]
      simpa [Sum.inl.injEq] using hbP σ τ
    · rw [hb0l, hb0r, horth _ _ (bP σ).2 (bK τ).2]
      simp
    · rw [hb0r, hb0l, hsymm, horth _ _ (bP τ).2 (bK σ).2]
      simp
    · rw [hb0r, hb0r]
      have := hbK σ τ
      simp only [LinearMap.neg_apply] at this
      by_cases h : σ = τ
      · subst h
        simp only [↓reduceIte] at this
        simp only [↓reduceIte, Sum.isRight_inr]
        linarith
      · rw [ite_eq_right h] at this
        simp only [Sum.inr.injEq, h, ↓reduceIte]
        linarith
  have hε (i : Fin (p + k)) : ε i * ε i = 1 := by
    simp only [ε]
    split_ifs <;> norm_num
  have hB : B.Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · by_contra hx0
      have h := hpos x hx0
      rw [hx (s x)] at h
      exact lt_irrefl _ h
    · by_contra hy0
      have h := hpos y hy0
      rw [hsymm, hy (s y)] at h
      exact lt_irrefl _ h
  have hdual (i : Fin (p + k)) : B.dualBasis hB b i = ε i • b i := by
    apply (B.dualBasis hB b).repr.injective
    ext j
    rw [Basis.repr_self, LinearMap.BilinForm.dualBasis_repr_apply,
      LinearMap.BilinForm.smul_left, hpair, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      simp [hε]
    · simp [h]
  -- the Casimir
  let f := realGenerator (L := L)
  have hcas : Langlands.Algebra.LieCasimir.casimirImage B hB b f =
      ∑ i, (if i ∈ J then (-1 : ℂ) else 1) •
        UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] b i) ^ 2 := by
    unfold Langlands.Algebra.LieCasimir.casimirImage
    apply Finset.sum_congr rfl
    intro i _
    rw [hdual, map_smul, realGenerator_apply, mul_smul_comm, pow_two]
    by_cases hi : i ∈ J
    · simp only [ε, hi, ↓reduceIte, neg_one_smul]
    · simp only [ε, hi, ↓reduceIte, one_smul]
  refine ⟨p + k, b, J, b.span_eq, ?_, ?_⟩
  · intro j hj
    obtain ⟨σ, rfl⟩ := finSumFinEquiv.surjective j
    have hj' : σ.isRight := (hJ σ).mp hj
    rw [hb]
    rcases σ with σ | σ
    · simp at hj'
    · rw [hb0r]
      exact (hK _).mp (bK σ).2
  · rw [← sum_signed_eq J, ← hcas]
    exact isComplexCasimir_image B hB hInv b

end Signed

end Langlands.Algebra.SignedCartanCasimir
