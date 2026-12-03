import Langlands.Shimura.Coefficients.AlgebraicCurveCoefficients

/-! # Square-zero unipotent curves in similitude groups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open AlgebraicCurve
open scoped TensorProduct Polynomial

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]
  (σ : AlgebraInvolution k A) {S T : Type} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

private theorem smul_sq_zero (X : S ⊗[k] A) (hXX : X * X = 0) (s t : S) :
    (s • X) * (t • X) = 0 := by
  rw [smul_mul_smul_comm, hXX, smul_zero]

/-- The similitude `1 + tX` of multiplier one for an anti-invariant square-zero direction. -/
def squareZeroPoint (X : S ⊗[k] A) (hX : σ.baseChange S X = -X) (hXX : X * X = 0) (t : S) :
    σ.Points S := by
  have h₁ : (1 + t • X) * (1 - t • X) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_sq_zero X hXX, sub_zero]
    abel_nf
  have h₂ : (1 - t • X) * (1 + t • X) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_sq_zero X hXX, add_zero]
    abel_nf
  refine ⟨(⟨1 + t • X, 1 - t • X, h₁, h₂⟩, 1), ((σ.baseChange S).mem_similitudes_iff _).mpr ?_⟩
  change (1 + t • X) * σ.baseChange S (1 + t • X) = algebraMap S (S ⊗[k] A) 1
  rw [(σ.baseChange S).apply_add, (σ.baseChange S).apply_one, (σ.baseChange S).apply_smul,
    hX, smul_neg, ← sub_eq_add_neg, _root_.map_one]
  exact h₁

@[simp] theorem squareZeroPoint_val (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
    (hXX : X * X = 0) (t : S) :
    ((σ.squareZeroPoint X hX hXX t).val.1 : S ⊗[k] A) = 1 + t • X := rfl

@[simp] theorem squareZeroPoint_zero (X : S ⊗[k] A) (hX : σ.baseChange S X = -X) (hXX : X * X = 0) :
    σ.squareZeroPoint X hX hXX 0 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change 1 + (0 : S) • X = 1
    simp
  · rfl

/-- These points form an additive one-parameter subgroup. -/
theorem squareZeroPoint_add (X : S ⊗[k] A) (hX : σ.baseChange S X = -X) (hXX : X * X = 0) (s t : S) :
    σ.squareZeroPoint X hX hXX (s + t) = σ.squareZeroPoint X hX hXX s * σ.squareZeroPoint X hX hXX t := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change 1 + (s + t) • X = (1 + s • X) * (1 + t • X)
    rw [add_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_sq_zero X hXX, add_zero]
    abel_nf
  · change (1 : Sˣ) = 1 * 1
    rw [one_mul]

private theorem sqzero_map_involution (f : S →ₐ[k] T) {X : S ⊗[k] A}
    (hX : σ.baseChange S X = -X) : σ.baseChange T (changeCoefficients f X) = -changeCoefficients f X := by
  rw [← σ.changeCoefficients_involution, hX, map_neg]

private theorem sqzero_map (f : S →ₐ[k] T) {X : S ⊗[k] A}
    (hXX : X * X = 0) : changeCoefficients f X * changeCoefficients f X = 0 := by
  rw [← _root_.map_mul, hXX, map_zero]

private theorem changeCoefficients_smul_coeff (f : S →ₐ[k] T) (s : S) (X : S ⊗[k] A) :
    changeCoefficients f (s • X) = f s • changeCoefficients f X := by
  rw [Algebra.smul_def, _root_.map_mul, changeCoefficients_scalar, ← Algebra.smul_def]

/-- Changing the coefficient algebra applies the coefficient map to the parameter and direction. -/
theorem pointsMap_squareZeroPoint (f : S →ₐ[k] T) (X : S ⊗[k] A)
    (hX : σ.baseChange S X = -X) (hXX : X * X = 0) (t : S) :
    σ.pointsMap f (σ.squareZeroPoint X hX hXX t) =
      σ.squareZeroPoint (changeCoefficients f X) (sqzero_map_involution σ f hX) (sqzero_map f hXX) (f t) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients f (1 + t • X) = 1 + f t • changeCoefficients f X
    rw [map_add, _root_.map_one, changeCoefficients_smul_coeff]
  · apply Units.ext
    exact _root_.map_one f

/-- The polynomial point whose scalar evaluations are `1 + tX`. -/
def squareZeroPolynomialPoint (X : S ⊗[k] A) (hX : σ.baseChange S X = -X) (hXX : X * X = 0) :
    σ.Points S[X] :=
  let f := IsScalarTower.toAlgHom k S S[X]
  σ.squareZeroPoint (changeCoefficients f X) (sqzero_map_involution σ f hX) (sqzero_map f hXX) Polynomial.X

private theorem changeCoefficients_polynomial_evaluation {U : Type} [CommRing U]
    [Algebra k U] [Algebra S U] [IsScalarTower k S U] (f : S[X] →ₐ[S] U) (X : S ⊗[k] A) :
    changeCoefficients (f.restrictScalars k) (changeCoefficients (IsScalarTower.toAlgHom k S S[X]) X) =
      changeCoefficients (IsScalarTower.toAlgHom k S U) X := by
  induction X using TensorProduct.inductionOn with
  | tmul s a =>
    rw [changeCoefficients_tmul, changeCoefficients_tmul, changeCoefficients_tmul]
    change f (algebraMap S S[X] s) ⊗ₜ[k] a = algebraMap S U s ⊗ₜ[k] a
    rw [f.commutes]
  | add X Y hX hY => simp only [map_add, hX, hY]

/-- Evaluation sends the polynomial point to the original one-parameter subgroup. -/
theorem polynomialPoint_squareZero (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
    (hXX : X * X = 0) (s : S) :
    σ.pointsMap ((Polynomial.aeval s).restrictScalars k) (σ.squareZeroPolynomialPoint X hX hXX) =
      σ.squareZeroPoint X hX hXX s := by
  unfold squareZeroPolynomialPoint
  rw [pointsMap_squareZeroPoint]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change 1 + Polynomial.aeval s Polynomial.X • changeCoefficients ((Polynomial.aeval s).restrictScalars k)
      (changeCoefficients (IsScalarTower.toAlgHom k S S[X]) X) = 1 + s • X
    rw [Polynomial.aeval_X, changeCoefficients_polynomial_evaluation]
    have he (Z : S ⊗[k] A) : changeCoefficients (A := A) (IsScalarTower.toAlgHom k S S) Z = Z := by
      induction Z using TensorProduct.inductionOn with
      | tmul s a => rfl
      | add X Y hX hY => simp only [map_add, hX, hY]
    exact congrArg (fun Z => 1 + s • Z) (he X)
  · rfl

/-- At every parameter the polynomial jet is the value of the curve times the same tangent
point translated from the identity. -/
theorem jet_squareZeroPolynomialPoint (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
    (hXX : X * X = 0) (h : X + σ.baseChange S X = algebraMap S (S ⊗[k] A) 0) (s : S) :
    σ.pointsMap ((polynomialJet s).restrictScalars k) (σ.squareZeroPolynomialPoint X hX hXX) =
      σ.pointsMap (DualRing.inl (R := k))
        (σ.pointsMap ((Polynomial.aeval s).restrictScalars k) (σ.squareZeroPolynomialPoint X hX hXX)) *
        σ.tangentPoint X 0 h := by
  rw [polynomialPoint_squareZero, pointsMap_squareZeroPoint]
  unfold squareZeroPolynomialPoint
  rw [pointsMap_squareZeroPoint]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change 1 + polynomialJet s Polynomial.X • changeCoefficients ((polynomialJet s).restrictScalars k)
      (changeCoefficients (IsScalarTower.toAlgHom k S S[X]) X) =
      (1 + (DualRing.inl (R := k)) s • dualInclusion X) * (1 + (DualRing.eps : DualRing S) • dualInclusion X)
    rw [polynomialJet_X, changeCoefficients_polynomial_evaluation]
    change 1 + (algebraMap S (DualRing S) s + (1 : S) • DualRing.eps) • dualInclusion X = _
    rw [one_smul, add_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      smul_sq_zero (dualInclusion X) (sqzero_map (DualRing.inl (R := k)) hXX), add_zero]
    let e : DualRing S := DualRing.eps
    change 1 + (algebraMap S (DualRing S) s • dualInclusion X + e • dualInclusion X) =
      1 + e • dualInclusion X + algebraMap S (DualRing S) s • dualInclusion X
    abel_nf
  · apply Units.ext
    change (1 : DualRing S) = 1 * (1 + (0 : S) • DualRing.eps)
    rw [zero_smul, add_zero, one_mul]

section Action

variable {k S A W : Type} [Field k] [Field S] [Algebra k S] [Ring A] [Algebra k A]
  [AddCommGroup W] [Module k W] {σ : AlgebraInvolution k A}
  (ρ : σ.AlgebraicRepresentation W) (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
  (hXX : X * X = 0) (h : X + σ.baseChange S X = algebraMap S (S ⊗[k] A) 0)

/-- A vector fixed by all scalar points of the square-zero curve is killed by the tangent. -/
theorem tangentDifferential_squareZero_apply_eq_zero [Infinite S] (v : S ⊗[k] W)
    (hv : ∀ s, ρ.act S (σ.squareZeroPoint X hX hXX s) v = v) :
    ρ.tangentDifferential X 0 h v = 0 := by
  by_contra hn
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero S hn
  let g := σ.squareZeroPolynomialPoint X hX hXX
  let p := coefficient ℓ (ρ.act S[X] g (constantVector v))
  have hp : p = Polynomial.C (ℓ v) := by
    apply Polynomial.funext
    intro s
    have he := coefficient_act_map ρ (Polynomial.aeval s) g v ℓ
    dsimp only [g] at he
    rw [σ.polynomialPoint_squareZero, constantVector_self, hv, coefficient_self] at he
    simpa only [p, g, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, Polynomial.eval_C] using he.symm
  have hjet : σ.pointsMap ((polynomialJet (0 : S)).restrictScalars k) g = σ.tangentPoint X 0 h := by
    dsimp only [g]
    rw [σ.jet_squareZeroPolynomialPoint X hX hXX h, σ.polynomialPoint_squareZero,
      σ.squareZeroPoint_zero, _root_.map_one, one_mul]
  have hd := congrArg (DualRing.snd : DualRing S →ₗ[S] S)
    (coefficient_act_map ρ (polynomialJet (0 : S)) g v ℓ)
  change DualRing.snd _ = DualRing.snd (polynomialJet 0 p) at hd
  have hv' : (constantVector v : DualRing S ⊗[k] W) = dualIncl W v := rTensor_inl_eq_dualIncl v
  rw [hjet, hv', snd_coefficient, ← ρ.tangentDifferential_apply, snd_polynomialJet, hp,
    Polynomial.derivative_C, Polynomial.eval_zero] at hd
  exact hℓ hd

end Action

end Langlands.Shimura.AlgebraInvolution
