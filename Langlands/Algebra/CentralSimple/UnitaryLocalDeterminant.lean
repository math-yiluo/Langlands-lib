import Langlands.Algebra.CentralSimple.UnitaryLocalWitt
import Langlands.LinearAlgebra.EpsilonHermitian.Witt
import Mathlib.Data.Matrix.Block

/-! # The determinant criterion for local Hermitian congruence -/

noncomputable section

open Langlands.GroupScheme Langlands.GroupScheme.SU3Root Langlands.GroupScheme.HermitianRoot
open Langlands.Shimura Langlands.Shimura.FiniteUnitary
open scoped Matrix

universe u

namespace Langlands.CentralSimple.UnitaryLocalWitt

private def orthogonalDifference {L : Type*} [Field L] {c : RingInvolution L}
    {n : ℕ} (H J : HermitianMatrix.Form c (Fin n)) :
    EpsilonHermitianForm (RingInvo.ofInvolutive c.bar.toRingHom c.bar_bar) 1
      ((Fin n → L) × (Fin n → L)) where
  toFun x y := H.linearFirst x.1 y.1 - J.linearFirst x.2 y.2
  map_add_left' x y z := by
    change H.linearFirst (x.1 + y.1) z.1 - J.linearFirst (x.2 + y.2) z.2 = _
    simp only [map_add, LinearMap.add_apply]
    abel
  map_smul_left' a x y := by
    change H.linearFirst (a • x.1) y.1 - J.linearFirst (a • x.2) y.2 = _
    rw [H.linearFirst.map_smul, J.linearFirst.map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    exact (mul_sub a _ _).symm
  conj_swap' x y := by
    change H.linearFirst y.1 x.1 - J.linearFirst y.2 x.2 =
      (((1 : ℤˣ) : ℤ) : L) *
        RingInvo.conj (RingInvo.ofInvolutive c.bar.toRingHom c.bar_bar)
          (H.linearFirst x.1 y.1 - J.linearFirst x.2 y.2)
    rw [Units.val_one, Int.cast_one, one_mul]
    change H.linearFirst y.1 x.1 - J.linearFirst y.2 x.2 =
      c.bar (H.linearFirst x.1 y.1 - J.linearFirst x.2 y.2)
    rw [map_sub, H.bar_linearFirst, J.bar_linearFirst]

@[simp] private theorem orthogonalDifference_apply {L : Type*} [Field L] {c : RingInvolution L}
    {n : ℕ} (H J : HermitianMatrix.Form c (Fin n)) (x y : (Fin n → L) × (Fin n → L)) :
    orthogonalDifference H J x y = H.linearFirst x.1 y.1 - J.linearFirst x.2 y.2 := rfl

private theorem cancelOrthogonalDifference {L : Type*} [Field L] [NeZero (2 : L)]
    {c : RingInvolution L} {n : ℕ} (H G J : HermitianMatrix.Form c (Fin n))
    (e : EpsilonHermitianForm.IsometryEquiv (orthogonalDifference H J)
      (orthogonalDifference G J)) :
    ∃ f : (Fin n → L) ≃ₗ[L] (Fin n → L), ∀ x y,
      G.linearFirst (f x) (f y) = H.linearFirst x y := by
  let V := Fin n → L
  let W := V × V
  let k := orthogonalDifference G J
  have hk : k.Nondegenerate := by
    intro x hx
    apply Prod.ext
    · apply G.eq_zero_of_pairing_right
      intro y
      have h0 := hx (y, 0)
      change G.pairing y x.1 - J.pairing 0 x.2 = 0 at h0
      rwa [HermitianMatrix.Form.pairing_zero_left, sub_zero] at h0
    · apply J.eq_zero_of_pairing_right
      intro y
      have h0 := hx (0, y)
      change G.pairing 0 x.1 - J.pairing y x.2 = 0 at h0
      rwa [HermitianMatrix.Form.pairing_zero_left, zero_sub, neg_eq_zero] at h0
  let U := (LinearMap.fst L V V).ker
  let σ : U →ₗ[L] W := e.toLinearEquiv.toLinearMap.comp U.subtype
  obtain ⟨g, hg⟩ := EpsilonHermitianForm.exists_isometry_extend_of_injective hk U σ
    (e.toLinearEquiv.injective.comp Subtype.val_injective) (fun x y => by
      have hx : (x : W).1 = 0 := x.property
      change k (e x) (e y) = k x y
      rw [e.map_app]
      change H.linearFirst (x : W).1 (y : W).1 - J.linearFirst (x : W).2 (y : W).2 =
        G.linearFirst (x : W).1 (y : W).1 - J.linearFirst (x : W).2 (y : W).2
      simp only [hx, map_zero, LinearMap.zero_apply])
  let j : W ≃ₗ[L] W := e.toLinearEquiv.trans ((g⁻¹ : k.isometryGroup) : W ≃ₗ[L] W)
  have hj (x y : W) : k (j x) (j y) = orthogonalDifference H J x y := by
    change k (((g⁻¹ : k.isometryGroup) : W ≃ₗ[L] W) (e x))
      (((g⁻¹ : k.isometryGroup) : W ≃ₗ[L] W) (e y)) = _
    rw [EpsilonHermitianForm.isometryGroup_apply, e.map_app]
  have hj₂ (y : V) : j (0, y) = (0, y) := by
    have h := hg ⟨(0, y), rfl⟩
    change (g : W ≃ₗ[L] W) (0, y) = e (0, y) at h
    change ((g⁻¹ : k.isometryGroup) : W ≃ₗ[L] W) (e (0, y)) = _
    rw [← h, EpsilonHermitianForm.isometryGroup_coe_inv_apply']
  have hfirst (x : V) : (j (x, 0)).2 = 0 := by
    apply J.eq_zero_of_pairing_right
    intro y
    have h0 := hj (x, 0) (0, y)
    rw [hj₂] at h0
    change G.pairing 0 (j (x, 0)).1 - J.pairing y (j (x, 0)).2 =
      H.pairing 0 x - J.pairing y 0 at h0
    rwa [HermitianMatrix.Form.pairing_zero_left, HermitianMatrix.Form.pairing_zero_left,
      HermitianMatrix.Form.pairing_zero_right, sub_zero, zero_sub, neg_eq_zero] at h0
  let f := (LinearMap.fst L V V).comp (j.toLinearMap.comp (LinearMap.inl L V V))
  have hf : Function.Injective f := by
    intro x y he
    exact congrArg Prod.fst (j.injective (Prod.ext he ((hfirst x).trans (hfirst y).symm)))
  refine ⟨LinearEquiv.ofInjectiveEndo f hf, fun x y => ?_⟩
  have h := hj (x, 0) (y, 0)
  simp only [orthogonalDifference_apply, k, hfirst, map_zero, sub_zero] at h
  exact h

private def blockGram {L : Type*} [Field L] {c : RingInvolution L}
    {n : ℕ} (H J : HermitianMatrix.Form c (Fin n)) :
    HermitianMatrix.Form c (Fin n ⊕ Fin n) where
  gram :=
    { val := Matrix.fromBlocks (H.gram : Matrix (Fin n) (Fin n) L) 0 0 (-(J.gram : Matrix (Fin n) (Fin n) L))
      inv := Matrix.fromBlocks (↑H.gram⁻¹ : Matrix (Fin n) (Fin n) L) 0 0 (-(↑J.gram⁻¹ : Matrix (Fin n) (Fin n) L))
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        simp [Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        simp [Matrix.fromBlocks_one] }
  hermitian := by
    change HermitianMatrix.adjoint c (Matrix.fromBlocks (H.gram : Matrix (Fin n) (Fin n) L) 0 0
      (-(J.gram : Matrix (Fin n) (Fin n) L))) = Matrix.fromBlocks (H.gram : Matrix (Fin n) (Fin n) L) 0 0
        (-(J.gram : Matrix (Fin n) (Fin n) L))
    ext (i | i) (j | j) <;> simp [HermitianMatrix.adjoint, H.bar_gram, J.bar_gram]

@[simp] private theorem blockGram_apply {L : Type*} [Field L] {c : RingInvolution L}
    {n : ℕ} (H J : HermitianMatrix.Form c (Fin n)) (x y : (Fin n ⊕ Fin n) → L) :
    (blockGram H J).linearFirst x y =
      orthogonalDifference H J
        (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) L L x)
        (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) L L y) := by
  rw [HermitianMatrix.Form.linearFirst_eq_dotProduct]
  change dotProduct (fun i => c.bar (y i)) ((Matrix.fromBlocks
    (H.gram : Matrix (Fin n) (Fin n) L) 0 0 (-(J.gram : Matrix (Fin n) (Fin n) L))).mulVec x) =
      H.linearFirst (x ∘ Sum.inl) (y ∘ Sum.inl) - J.linearFirst (x ∘ Sum.inr) (y ∘ Sum.inr)
  rw [Matrix.fromBlocks_mulVec, H.linearFirst_eq_dotProduct, J.linearFirst_eq_dotProduct]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.neg_mulVec, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    Function.comp_apply, sub_eq_add_neg]

private theorem congruence_pairing {L : Type*} [Field L] {c : RingInvolution L}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (H G : HermitianMatrix.Form c ι)
    (P : (Matrix ι ι L)ˣ)
    (hP : HermitianMatrix.adjoint c (P : Matrix ι ι L) * (G.gram : Matrix ι ι L) *
      (P : Matrix ι ι L) = (H.gram : Matrix ι ι L)) (x y : ι → L) :
    G.linearFirst ((Matrix.GeneralLinearGroup.toLin P).toLinearEquiv x)
      ((Matrix.GeneralLinearGroup.toLin P).toLinearEquiv y) =
      H.linearFirst x y := by
  simp only [HermitianMatrix.Form.linearFirst_eq_dotProduct]
  change dotProduct (fun i => c.bar (((P : Matrix ι ι L).mulVec y) i))
    ((G.gram : Matrix ι ι L).mulVec ((P : Matrix ι ι L).mulVec x)) = _
  have hmap : (fun i => c.bar (((P : Matrix ι ι L).mulVec y) i)) =
      ((P : Matrix ι ι L).map c.bar).mulVec (c.bar ∘ y) :=
    funext (RingHom.map_mulVec c.bar.toRingHom (P : Matrix ι ι L) y)
  rw [hmap]
  calc
    _ = dotProduct (c.bar ∘ y) ((HermitianMatrix.adjoint c (P : Matrix ι ι L)).mulVec
        ((G.gram : Matrix ι ι L).mulVec ((P : Matrix ι ι L).mulVec x))) := by
      exact (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec _ _ _).symm
    _ = _ := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP]
      rfl

variable {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [NeZero (2 : L)]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {n : ℕ}
  (c : AlgebraInvolution K L) (hbar : ∀ x, (fieldInvolution K L).bar x = c x)

local notation "M" => Matrix (Fin n) (Fin n) L
local notation "θ" => matrixTranspose c n

include hbar in
/-- In every rank, two nonsingular Hermitian Gram matrices over a quadratic extension of
a nonarchimedean local field are congruent when their determinants differ by a norm. -/
theorem exists_congruence_of_det_ratio_norm (H G : Mˣ) (hH : θ (H : M) = H)
    (hG : θ (G : M) = G) {b : L} (hb : c b * b * (G : M).det = (H : M).det) :
    ∃ P : Mˣ, θ (P : M) * (G : M) * (P : M) = (H : M) := by
  classical
  let k := fieldInvolution K L
  have hadj {m : ℕ} (X : Matrix (Fin m) (Fin m) L) :
      HermitianMatrix.adjoint k X = matrixTranspose c m X := by
    ext i j
    exact hbar (X j i)
  let H' : HermitianMatrix.Form k (Fin n) := ⟨H, (hadj (H : M)).trans hH⟩
  let G' : HermitianMatrix.Form k (Fin n) := ⟨G, (hadj (G : M)).trans hG⟩
  let ρ := Matrix.reindexRingEquiv L (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))
  let M₂ := Matrix (Fin (n + n)) (Fin (n + n)) L
  have hρ (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L) :
      HermitianMatrix.adjoint k (ρ X) = ρ (HermitianMatrix.adjoint k X) := by
    ext i j
    rfl
  let B (J : HermitianMatrix.Form k (Fin n)) := Units.map ρ.toMonoidHom (blockGram J G').gram
  have hB (J : HermitianMatrix.Form k (Fin n)) :
      matrixTranspose c (n + n) (B J : M₂) = B J := by
    rw [← hadj]
    exact (hρ _).trans (congrArg ρ (blockGram J G').hermitian)
  have hdet (J : HermitianMatrix.Form k (Fin n)) :
      (B J : M₂).det =
        (J.gram : M).det * ((-1 : L) ^ n * (G : M).det) := by
    change ((Matrix.fromBlocks (J.gram : M) 0 0 (-(G : M))).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).det = _
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg,
      Fintype.card_fin]
  have hGdet : c (G : M).det = (G : M).det := by
    rw [← hbar]
    have h := congrArg Matrix.det G'.hermitian
    change (((G : M).map k.bar).transpose).det = (G : M).det at h
    rw [Matrix.det_transpose] at h
    exact (k.bar.toRingHom.map_det (G : M)).trans h
  have hsquare : (-1 : L) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hb₁ : c (b * (G : M).det) * (b * (G : M).det) =
      (-1) ^ ((n + n) / 2) * (B H' : M₂).det := by
    rw [c.apply_mul, hGdet, hdet, show (n + n) / 2 = n by omega]
    calc
      _ = (c b * b * (G : M).det) * (G : M).det := by ring
      _ = _ := by
        rw [hb]
        linear_combination -(H : M).det * (G : M).det * hsquare
  have hb₂ : c (G : M).det * (G : M).det =
      (-1) ^ ((n + n) / 2) * (B G' : M₂).det := by
    rw [hGdet, hdet, show (n + n) / 2 = n by omega]
    change (G : M).det * (G : M).det = _
    linear_combination -(G : M).det ^ 2 * hsquare
  have hn : Even (n + n) := ⟨n, rfl⟩
  obtain ⟨P₁, h₁⟩ := exists_even_gram_congruence c hbar hn (B H') (hB H') hb₁
  obtain ⟨P₂, h₂⟩ := exists_even_gram_congruence c hbar hn (B G') (hB G') hb₂
  let Q := P₂ * P₁⁻¹
  have hQ : HermitianMatrix.adjoint k (Q : M₂) * (B G' : M₂) *
      (Q : M₂) = (B H' : M₂) := by
    rw [← hadj] at h₁ h₂
    have hinv : HermitianMatrix.adjoint k (↑P₁⁻¹ : M₂) *
        HermitianMatrix.adjoint k (P₁ : M₂) = 1 := by
      rw [← HermitianMatrix.adjoint_mul, Units.mul_inv, HermitianMatrix.adjoint_one]
    calc
      _ = HermitianMatrix.adjoint k (↑P₁⁻¹ : M₂) *
          (HermitianMatrix.adjoint k (P₂ : M₂) * (B G' : M₂) *
            (P₂ : M₂)) * (↑P₁⁻¹ : M₂) := by
        simp only [Q, Units.val_mul, HermitianMatrix.adjoint_mul, mul_assoc]
      _ = _ := by
        rw [h₂, ← h₁]
        calc
          _ = (HermitianMatrix.adjoint k (↑P₁⁻¹ : M₂) *
              HermitianMatrix.adjoint k (P₁ : M₂)) * (B H' : M₂) *
              ((P₁ : M₂) * (↑P₁⁻¹ : M₂)) := by simp only [mul_assoc]
          _ = _ := by rw [hinv, Units.mul_inv, one_mul, mul_one]
  let P := Units.map ρ.symm.toMonoidHom Q
  have hP : HermitianMatrix.adjoint k (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L) *
      ((blockGram G' G').gram : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L) *
        (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L) = (blockGram H' G').gram := by
    apply ρ.injective
    have hval : ρ (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L) = (Q : M₂) :=
      ρ.apply_symm_apply _
    rw [map_mul, map_mul, ← hρ, hval]
    exact hQ
  let φ := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) L L
  let e : EpsilonHermitianForm.IsometryEquiv (orthogonalDifference H' G')
      (orthogonalDifference G' G') :=
    ⟨(φ.symm.trans (Matrix.GeneralLinearGroup.toLin P).toLinearEquiv).trans φ, fun x y => by
      have h0 := congruence_pairing (blockGram H' G') (blockGram G' G') P hP (φ.symm x) (φ.symm y)
      rw [blockGram_apply, blockGram_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply] at h0
      exact h0⟩
  obtain ⟨f, hf⟩ := cancelOrthogonalDifference H' G' G' e
  refine ⟨MultiHyperbolic.coordinateMatrix f, Matrix.ext fun i j => ?_⟩
  rw [← hadj]
  change ((((MultiHyperbolic.coordinateMatrix f : M).map k.bar).transpose *
    (G : M) * (MultiHyperbolic.coordinateMatrix f : M)) i j) = _
  rw [MultiHyperbolic.coordinateMatrix_congruence_apply, ← G'.linearFirst_eq_dotProduct,
    hf, HermitianMatrix.Form.linearFirst_apply, HermitianMatrix.Form.pairing_single_left]
  simp [H', Matrix.mulVec, dotProduct, Pi.single_apply]

end Langlands.CentralSimple.UnitaryLocalWitt
