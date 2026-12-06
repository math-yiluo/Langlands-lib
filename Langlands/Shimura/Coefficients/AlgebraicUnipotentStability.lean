import Langlands.Shimura.Coefficients.AlgebraicCurveCoefficients

/-! # Invariant subspaces for square-zero unipotent curves -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open AlgebraicCurve
open scoped TensorProduct Polynomial

universe u

section Curves

variable {k S : Type u} {A : Type*} [CommRing k] [CommRing S] [Algebra k S]
  [Ring A] [Algebra k A] {σ : AlgebraInvolution k A}

private theorem smul_mul_smul_of_sqZero {X : S ⊗[k] A} (hXX : X * X = 0) (s t : S) :
    (s • X) * (t • X) = 0 := by
  rw [smul_mul_smul_comm, hXX, smul_zero]

/-- The multiplier-one unipotent point `1 + tX` in an anti-invariant square-zero direction. -/
def squareZeroUnipotentPoint (σ : AlgebraInvolution k A) (X : S ⊗[k] A)
    (hX : σ.baseChange S X = -X) (hXX : X * X = 0) (t : S) : σ.Points S := by
  have h₁ : (1 + t • X) * (1 - t • X) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_smul_of_sqZero hXX, sub_zero]
    abel_nf
  have h₂ : (1 - t • X) * (1 + t • X) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_of_sqZero hXX, add_zero]
    abel_nf
  refine ⟨(⟨1 + t • X, 1 - t • X, h₁, h₂⟩, 1), ((σ.baseChange S).mem_similitudes_iff _).mpr ?_⟩
  change (1 + t • X) * σ.baseChange S (1 + t • X) = algebraMap S (S ⊗[k] A) 1
  rw [(σ.baseChange S).apply_add, (σ.baseChange S).apply_one, (σ.baseChange S).apply_smul,
    hX, smul_neg, ← sub_eq_add_neg, _root_.map_one]
  exact h₁

@[simp] theorem squareZeroUnipotentPoint_val (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
    (hXX : X * X = 0) (t : S) :
    ((σ.squareZeroUnipotentPoint X hX hXX t).val.1 : S ⊗[k] A) = 1 + t • X := rfl

private theorem squareZeroUnipotentPoint_zero (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
    (hXX : X * X = 0) : σ.squareZeroUnipotentPoint X hX hXX 0 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change 1 + (0 : S) • X = 1
    rw [zero_smul, add_zero]
  · rfl

private def squareZeroUnipotentPolynomial (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
    (hXX : X * X = 0) : σ.Points S[X] := by
  let f := IsScalarTower.toAlgHom k S S[X]
  exact σ.squareZeroUnipotentPoint (changeCoefficients f X)
    (by rw [← σ.changeCoefficients_involution, hX, map_neg])
    (by rw [← _root_.map_mul, hXX, map_zero]) Polynomial.X

private theorem polynomialUnipotent_eval_val {T : Type u} [CommRing T] [Algebra k T]
    [Algebra S T] [IsScalarTower k S T] (f : S[X] →ₐ[S] T)
    (X : S ⊗[k] A) (hX : σ.baseChange S X = -X) (hXX : X * X = 0) :
    ((σ.pointsMap (f.restrictScalars k) (squareZeroUnipotentPolynomial X hX hXX)).val.1 : T ⊗[k] A) =
      1 + f Polynomial.X • changeCoefficients (IsScalarTower.toAlgHom k S T) X := by
  change changeCoefficients (f.restrictScalars k)
    (1 + Polynomial.X • changeCoefficients (IsScalarTower.toAlgHom k S S[X]) X) = _
  rw [map_add, _root_.map_one, Algebra.smul_def, _root_.map_mul, changeCoefficients_scalar,
    ← Algebra.smul_def, ← AlgHom.comp_apply, ← changeCoefficients_comp]
  have hf : (f.restrictScalars k).comp (IsScalarTower.toAlgHom k S S[X]) =
      IsScalarTower.toAlgHom k S T := AlgHom.ext f.commutes
  rw [hf, AlgHom.restrictScalars_apply]

private theorem polynomialUnipotent_eval (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
    (hXX : X * X = 0) (s : S) :
    σ.pointsMap ((Polynomial.aeval s).restrictScalars k) (squareZeroUnipotentPolynomial X hX hXX) =
      σ.squareZeroUnipotentPoint X hX hXX s := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    rw [polynomialUnipotent_eval_val, Polynomial.aeval_X, squareZeroUnipotentPoint_val]
    have he : IsScalarTower.toAlgHom k S S = AlgHom.id k S :=
      AlgHom.ext Algebra.algebraMap_self_apply
    rw [he, changeCoefficients_id, AlgHom.id_apply]
  · apply Units.ext
    exact _root_.map_one (Polynomial.aeval s)

private theorem polynomialUnipotent_jet (X : S ⊗[k] A) (hX : σ.baseChange S X = -X)
    (hXX : X * X = 0) (h : X + σ.baseChange S X = algebraMap S (S ⊗[k] A) 0) (s : S) :
    σ.pointsMap ((polynomialJet s).restrictScalars k) (squareZeroUnipotentPolynomial X hX hXX) =
      σ.pointsMap (DualRing.inl (R := k)) (σ.squareZeroUnipotentPoint X hX hXX s) *
        σ.tangentPoint X 0 h := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    rw [polynomialUnipotent_eval_val, polynomialJet_X]
    change 1 + (algebraMap S (DualRing S) s + (1 : S) • DualRing.eps) • dualInclusion X =
      changeCoefficients (DualRing.inl (R := k)) (1 + s • X) *
        (1 + (DualRing.eps : DualRing S) • dualInclusion X)
    rw [map_add, _root_.map_one, Algebra.smul_def s X, _root_.map_mul, changeCoefficients_scalar,
      ← Algebra.smul_def, one_smul, add_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      smul_mul_smul_of_sqZero (X := dualInclusion X) (by rw [← _root_.map_mul, hXX, map_zero]), add_zero]
    change 1 + (algebraMap S (DualRing S) s • dualInclusion X +
      (DualRing.eps : DualRing S) • dualInclusion X) =
        1 + (DualRing.eps : DualRing S) • dualInclusion X +
          algebraMap S (DualRing S) s • dualInclusion X
    rw [add_assoc, add_comm (algebraMap S (DualRing S) s • dualInclusion X)]
  · apply Units.ext
    change (polynomialJet s) 1 = (DualRing.inl (R := k)) 1 * (1 + (0 : S) • DualRing.eps)
    rw [_root_.map_one, _root_.map_one, zero_smul, add_zero, one_mul]

end Curves

section Action

variable {k S : Type u} {A W : Type*} [Field k] [Field S] [Algebra k S]
  [Ring A] [Algebra k A] {σ : AlgebraInvolution k A} [AddCommGroup W] [Module k W]
  (ρ : σ.AlgebraicRepresentation W) (X : S ⊗[k] A) (hX : σ.baseChange S X = -X) (hXX : X * X = 0)

private abbrev unipotentCoefficient (ℓ : S ⊗[k] W →ₗ[S] S) (v : S ⊗[k] W) : S[X] :=
  coefficient ℓ (ρ.act S[X] (squareZeroUnipotentPolynomial X hX hXX) (constantVector v))

private theorem eval_unipotentCoefficient (ℓ : S ⊗[k] W →ₗ[S] S) (v : S ⊗[k] W) (s : S) :
    (unipotentCoefficient ρ X hX hXX ℓ v).eval s = ℓ (ρ.act S (σ.squareZeroUnipotentPoint X hX hXX s) v) := by
  have h := coefficient_act_map ρ (Polynomial.aeval s) (squareZeroUnipotentPolynomial X hX hXX) v ℓ
  rw [polynomialUnipotent_eval] at h
  simpa only [constantVector_self, coefficient_self, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id] using h.symm

private theorem derivative_unipotentCoefficient [Infinite S]
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[k] A) 0)
    (ℓ : S ⊗[k] W →ₗ[S] S) (v : S ⊗[k] W) :
    (unipotentCoefficient ρ X hX hXX ℓ v).derivative =
      unipotentCoefficient ρ X hX hXX ℓ (ρ.tangentDifferential X 0 h v) := by
  apply Polynomial.funext
  intro s
  have hd := congrArg (DualRing.snd : DualRing S →ₗ[S] S)
    (coefficient_act_map ρ (polynomialJet s) (squareZeroUnipotentPolynomial X hX hXX) v ℓ)
  have hv : (constantVector v : DualRing S ⊗[k] W) = dualIncl W v := rTensor_inl_eq_dualIncl v
  rw [snd_polynomialJet, polynomialUnipotent_jet X hX hXX h, _root_.map_mul, LinearEquiv.mul_apply, hv,
    ρ.act_tangentPoint_dualIncl, map_add, ρ.act_pointsMap_inl_dualIncl, ρ.act_pointsMap_inl_dualEps,
    snd_coefficient, map_add, dualSnd_dualIncl, dualSnd_dualEps, zero_add] at hd
  exact hd.symm.trans (eval_unipotentCoefficient ρ X hX hXX ℓ _ s).symm

/-- In characteristic zero, stability under the differential of a skew square-zero direction
implies stability under its unipotent points. The algebra and carrier may have arbitrary universes. -/
theorem stable_squareZeroUnipotentPoint_of_tangent [CharZero S]
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[k] A) 0)
    (V : Submodule S (S ⊗[k] W)) (hV : ∀ v ∈ V, ρ.tangentDifferential X 0 h v ∈ V)
    (t : S) (v : S ⊗[k] W) (hv : v ∈ V) : ρ.act S (σ.squareZeroUnipotentPoint X hX hXX t) v ∈ V := by
  by_contra hn
  obtain ⟨ℓ, hℓ, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let p := unipotentCoefficient ρ X hX hXX ℓ
  have h0 (v' : S ⊗[k] W) (hv' : v' ∈ V) : (p v').eval 0 = 0 := by
    rw [eval_unipotentCoefficient, squareZeroUnipotentPoint_zero, _root_.map_one]
    have hmem : ℓ v' ∈ V.map ℓ := Submodule.mem_map_of_mem hv'
    rwa [hm, Submodule.mem_bot] at hmem
  have hp (j : ℕ) (v' : S ⊗[k] W) (hv' : v' ∈ V) :
      ((⇑Polynomial.derivative)^[j] (p v')).eval 0 = 0 := by
    induction j generalizing v' with
    | zero => exact h0 v' hv'
    | succ j ih =>
      rw [Function.iterate_succ_apply, derivative_unipotentCoefficient ρ X hX hXX h]
      exact ih _ (hV v' hv')
  have heq : p v = 0 := by
    ext j
    have H := Polynomial.coeff_iterate_derivative (k := j) (p v) 0
    rw [Polynomial.coeff_zero_eq_eval_zero, hp j v hv, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul] at H
    rw [Polynomial.coeff_zero]
    exact (mul_eq_zero.mp H.symm).resolve_left (by exact_mod_cast j.factorial_ne_zero)
  exact hℓ ((eval_unipotentCoefficient ρ X hX hXX ℓ v t).symm.trans
    (show (p v).eval t = 0 by rw [heq, Polynomial.eval_zero]))

end Action

end Langlands.Shimura.AlgebraInvolution
