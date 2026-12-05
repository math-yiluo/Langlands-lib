import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.CyclicNormDeterminant
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # The determinant of the Galois conjugator for restriction of scalars -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {m d : ℕ}

private theorem mem_zpowers_of_isCyclicAlgebra {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    (τ : E ≃ₐ[F] E) : τ ∈ Subgroup.zpowers σ := by
  let : FiniteDimensional F E := hσ.1
  let : IsGalois F E := hσ.isGalois
  have hcard : Nat.card (Subgroup.zpowers σ) = Nat.card (E ≃ₐ[F] E) := by
    rw [Nat.card_zpowers, hσ.2.2.2.1, IsGalois.card_aut_eq_finrank F E, hσ.2.1]
  rw [Subgroup.eq_top_of_card_eq _ hcard]
  exact Subgroup.mem_top τ

private theorem det_galoisGenerator (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d) :
    LinearMap.det σ.toLinearMap = (-1 : F) ^ (d - 1) := by
  classical
  by_cases hd : d = 1
  · have hOne : σ = 1 := orderOf_eq_one_iff.mp (hσ.2.2.2.1.trans hd)
    rw [hOne, hd]
    simp
  let : FiniteDimensional F E := hσ.1
  let : IsGalois F E := hσ.isGalois
  let b := IsGalois.normalBasis F E
  let p : Equiv.Perm (E ≃ₐ[F] E) := Equiv.mulLeft σ
  have hne : σ ≠ 1 := fun h => hd (hσ.2.2.2.1.symm.trans (h ▸ orderOf_one))
  have hcycle : p.IsCycle := by
    refine ⟨1, ?_, ?_⟩
    · simpa only [p, Equiv.coe_mulLeft, mul_one] using hne
    · intro τ _
      obtain ⟨i, rfl⟩ := mem_zpowers_of_isCyclicAlgebra hσ τ
      exact ⟨i, by simp [p]⟩
  have hp : p.support = Finset.univ := by
    ext τ
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, p, Equiv.coe_mulLeft]
    intro h
    apply hne
    exact mul_right_cancel (h.trans (one_mul τ).symm)
  have hcard : Fintype.card (E ≃ₐ[F] E) = d := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F E, hσ.2.1]
  have hsign := congrArg (fun z : ℤˣ => ((z : ℤ) : F)) hcycle.sign
  simp only [hp, Finset.card_univ, hcard, Units.val_neg, Units.val_pow_eq_pow_val,
    Units.val_one, Int.cast_neg, Int.cast_pow, Int.cast_one] at hsign
  have hd' : d = (d - 1) + 1 := by have := hσ.pos; omega
  have hdSign : -(-1 : F) ^ d = (-1 : F) ^ (d - 1) := by
    conv_lhs => rw [hd', pow_succ, mul_neg_one, neg_neg]
  have hperm :
      LinearMap.toMatrix b b σ.toLinearMap = (p⁻¹).permMatrix F := by
    ext i j
    have hpoint : σ (b j) = b (p j) := by
      change σ (IsGalois.normalBasis F E j) = IsGalois.normalBasis F E (σ * j)
      rw [IsGalois.normalBasis_apply j, IsGalois.normalBasis_apply (σ * j), AlgEquiv.mul_apply]
    rw [LinearMap.toMatrix_apply, show σ.toLinearMap (b j) = σ (b j) from rfl, hpoint,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    by_cases h : p j = i
    · have h' : p⁻¹ i = j := by rw [← h]; exact p.symm_apply_apply j
      simp [h, h']
    · have h' : p.symm i ≠ j := by
        intro hj
        exact h (by rw [← hj]; exact p.apply_symm_apply i)
      have h'' : p⁻¹ i ≠ j := h'
      rw [ite_eq_right h, ite_eq_right h'']
  rw [← LinearMap.det_toMatrix b, hperm, Matrix.det_permutation, Equiv.Perm.sign_inv]
  exact hsign.trans hdSign

private def galoisMatrix (b : Module.Basis (Fin d) F E) (σ : E ≃ₐ[F] E) :
    GeneralLinear d F :=
  Units.map (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv σ.toLinearEquiv)

/-- In the chosen restriction-of-scalars basis, apply the same field
automorphism on every copy of the extension field. -/
def cyclicInductionGaloisConjugator (b : Module.Basis (Fin d) F E) (m : ℕ) (σ : E ≃ₐ[F] E) :
    GeneralLinear (m * d) F :=
  Units.map ((Matrix.reindexAlgEquiv F F finProdFinEquiv).toAlgHom.toMonoidHom.comp
    ((Matrix.compAlgEquiv (Fin m) (Fin d) F F).toAlgHom.toMonoidHom.comp
      (Matrix.scalar (Fin m)).toMonoidHom)) (galoisMatrix b σ)

/-- The extension-field automorphism on each block conjugates the embedded
matrix to the embedding of its entrywise conjugate. -/
theorem cyclicInductionGaloisConjugator_mul (b : Module.Basis (Fin d) F E)
    (σ : E ≃ₐ[F] E) (x : GeneralLinear m E) :
    cyclicInductionGaloisConjugator b m σ * restrictionEmbedding b m x =
      restrictionEmbedding b m (entrywiseAut σ m x) * cyclicInductionGaloisConjugator b m σ := by
  have hmul (a : E) :
      (galoisMatrix b σ).val * Algebra.leftMulMatrix b a =
        Algebra.leftMulMatrix b (σ a) * (galoisMatrix b σ).val := by
    change LinearMap.toMatrix b b σ.toLinearMap * Algebra.leftMulMatrix b a =
      Algebra.leftMulMatrix b (σ a) * LinearMap.toMatrix b b σ.toLinearMap
    simp only [Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_mul]
    apply congrArg (LinearMap.toMatrix b b)
    ext z
    change σ (a * z) = σ a * σ z
    exact map_mul σ a z
  apply Units.ext
  let e := Matrix.reindexAlgEquiv F F (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d))
  let c := Matrix.compAlgEquiv (Fin m) (Fin d) F F
  let B : Matrix (Fin m) (Fin m) (Matrix (Fin d) (Fin d) F) :=
    Matrix.scalar (Fin m) (galoisMatrix b σ).val
  let M : Matrix (Fin m) (Fin m) E →ₐ[F] Matrix (Fin m) (Fin m) (Matrix (Fin d) (Fin d) F) :=
    (Algebra.leftMulMatrix b).mapMatrix
  change e (c B) * e (c (M x.val)) =
    e (c (M (entrywiseAut σ m x).val)) * e (c B)
  have hB : B * M x.val = M (entrywiseAut σ m x).val * B := by
    apply Matrix.ext
    intro i j
    rw [show B = Matrix.diagonal (fun _ => (galoisMatrix b σ).val) from rfl,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact hmul (x.val i j)
  rw [← map_mul e, ← map_mul e, ← map_mul c, ← map_mul c, hB]

/-- The Galois conjugates of the extension matrix have conjugate restrictions of scalars. -/
theorem restrictionEmbedding_entrywiseAut_eq_conj (b : Module.Basis (Fin d) F E)
    (σ : E ≃ₐ[F] E) (x : GeneralLinear m E) :
    restrictionEmbedding b m (entrywiseAut σ m x) =
      cyclicInductionGaloisConjugator b m σ * restrictionEmbedding b m x *
        (cyclicInductionGaloisConjugator b m σ)⁻¹ := by
  rw [cyclicInductionGaloisConjugator_mul, mul_inv_cancel_right]

/-- The determinant of the Galois conjugator is the sign of the generator
permutation raised to the number of copies of the extension. -/
theorem determinant_cyclicInductionGaloisConjugator (b : Module.Basis (Fin d) F E)
    (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d) :
    GeneralLinear.determinant (cyclicInductionGaloisConjugator b m σ) =
      (-1 : Fˣ) ^ (m * (d - 1)) := by
  apply Units.ext
  let A := (galoisMatrix b σ).val
  let c := Matrix.compAlgEquiv (Fin m) (Fin d) F F
  change ((Matrix.reindexAlgEquiv F F finProdFinEquiv) (c (Matrix.scalar (Fin m) A))).det =
    ((-1 : Fˣ) ^ (m * (d - 1)) : Fˣ).val
  have hblock : c (Matrix.scalar (Fin m) A) =
      (Matrix.blockDiagonal (fun _ : Fin m => A)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    change (Matrix.scalar (Fin m) A) i j k l = _
    rw [Matrix.scalar_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have hA : A.det = (-1 : F) ^ (d - 1) := by
    change (LinearMap.toMatrix b b σ.toLinearMap).det = _
    rw [LinearMap.det_toMatrix, det_galoisGenerator σ hσ]
  rw [Matrix.det_reindexAlgEquiv, hblock, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp only [hA, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Nat.mul_comm]

end Langlands.BaseChange
