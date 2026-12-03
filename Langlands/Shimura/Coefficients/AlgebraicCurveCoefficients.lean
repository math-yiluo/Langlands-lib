import Langlands.Shimura.Coefficients.AlgebraicDifferential
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Langlands.Algebra.LaurentPolynomialEvaluation

/-! # Scalar coefficients and first-order evaluations of algebraic curves -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open AlgebraInvolution
open scoped TensorProduct Polynomial LaurentPolynomial

namespace AlgebraicCurve

section Coefficients

universe u

variable {k : Type u} {S T U W : Type*} [CommRing k] [CommRing S] [CommRing T] [CommRing U]
  [Algebra k S] [Algebra k T] [Algebra k U] [Algebra S T] [Algebra S U]
  [IsScalarTower k S T] [IsScalarTower k S U] [AddCommGroup W] [Module k W]

/-- Extend a functional on `S ⊗ W` to a functional on `T ⊗ W`. -/
def coefficient (ℓ : S ⊗[k] W →ₗ[S] S) : T ⊗[k] W →ₗ[T] T :=
  ((IsScalarTower.toAlgHom k S T).toLinearMap.comp
    ((ℓ.restrictScalars k).comp (TensorProduct.mk k S W 1))).liftBaseChange T

@[simp] theorem coefficient_tmul (ℓ : S ⊗[k] W →ₗ[S] S) (t : T) (w : W) :
    coefficient ℓ (t ⊗ₜ[k] w) = t * algebraMap S T (ℓ (1 ⊗ₜ[k] w)) := rfl

/-- Extending and evaluating a scalar coefficient commutes with coefficient change. -/
theorem coefficient_map (ℓ : S ⊗[k] W →ₗ[S] S) (f : T →ₐ[S] U) (x : T ⊗[k] W) :
    coefficient ℓ ((f.restrictScalars k).toLinearMap.rTensor W x) = f (coefficient ℓ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t w =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply,
      coefficient_tmul, _root_.map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem coefficient_self (ℓ : S ⊗[k] W →ₗ[S] S) (x : S ⊗[k] W) :
    (coefficient ℓ : S ⊗[k] W →ₗ[S] S) x = ℓ x := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    rw [coefficient_tmul, Algebra.algebraMap_self_apply]
    have he : s ⊗ₜ[k] w = s • ((1 : S) ⊗ₜ[k] w) := by simp [TensorProduct.smul_tmul']
    rw [he, map_smul, smul_eq_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The dual-number part of an extended scalar coefficient is the original functional applied
to the dual-number part of the tensor. -/
theorem snd_coefficient (ℓ : S ⊗[k] W →ₗ[S] S) (x : DualRing S ⊗[k] W) :
    DualRing.snd (coefficient ℓ x) = ℓ (dualSnd W x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t w =>
    rw [coefficient_tmul, dualSnd_tmul, DualRing.snd_mul, DualRing.snd_algebraMap,
      DualRing.fst_algebraMap, mul_zero, zero_add]
    have he : DualRing.snd t ⊗ₜ[k] w = (DualRing.snd t) • ((1 : S) ⊗ₜ[k] w) := by
      simp [TensorProduct.smul_tmul']
    rw [he, map_smul, smul_eq_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extend a coefficient vector by the inclusion of constants. -/
abbrev constantVector (x : S ⊗[k] W) : T ⊗[k] W :=
  (IsScalarTower.toAlgHom k S T).toLinearMap.rTensor W x

@[simp] theorem rTensor_constantVector (f : T →ₐ[S] U) (x : S ⊗[k] W) :
    (f.restrictScalars k).toLinearMap.rTensor W (constantVector x) = constantVector x := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    simp only [constantVector, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      AlgHom.restrictScalars_apply]
    change f (algebraMap S T s) ⊗ₜ[k] w = algebraMap S U s ⊗ₜ[k] w
    rw [f.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem constantVector_self (x : S ⊗[k] W) : (constantVector x : S ⊗[k] W) = x :=
  LinearMap.rTensor_id_apply W S x

/-- Naturality of the point action, evaluated in a scalar coefficient. -/
theorem coefficient_act_map {A : Type*} [Ring A] [Algebra k A]
    {σ : AlgebraInvolution k A} (ρ : σ.AlgebraicRepresentation W)
    {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]
    [Algebra k S] [Algebra k T] [Algebra k U] [Algebra S T] [Algebra S U]
    [IsScalarTower k S T] [IsScalarTower k S U]
    (f : T →ₐ[S] U) (g : σ.Points T) (x : S ⊗[k] W) (ℓ : S ⊗[k] W →ₗ[S] S) :
    coefficient ℓ (ρ.act U (σ.pointsMap (f.restrictScalars k) g) (constantVector x)) =
      f (coefficient ℓ (ρ.act T g (constantVector x))) := by
  have h := ρ.naturality (f.restrictScalars k) g (constantVector x)
  rw [rTensor_constantVector f] at h
  exact (congrArg (coefficient ℓ) h).trans (coefficient_map ℓ f _)

end Coefficients

section Polynomial

variable {S : Type*} [CommRing S]

/-- The first-order polynomial evaluation at `a`, sending the variable to `a + ε`. -/
def polynomialJet (a : S) : S[X] →ₐ[S] DualRing S := Polynomial.aeval (DualRing.mk a 1)

@[simp] theorem polynomialJet_X (a : S) : polynomialJet a Polynomial.X = DualRing.mk a 1 :=
  Polynomial.aeval_X _

@[simp] theorem fst_polynomialJet (a : S) (p : S[X]) :
    DualRing.fst (polynomialJet a p) = p.eval a := by
  have h : DualRing.fst.comp (polynomialJet a) = Polynomial.aeval a := by
    apply Polynomial.algHom_ext
    simp
  exact (DFunLike.congr_fun h p).trans (Polynomial.eval₂_id (x := a) (p := p))

@[simp] theorem snd_polynomialJet (a : S) (p : S[X]) :
    DualRing.snd (polynomialJet a p) = p.derivative.eval a := by
  induction p using Polynomial.induction_on with
  | C c => simp [polynomialJet]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, _root_.map_mul, DualRing.snd_mul, ih, fst_polynomialJet, polynomialJet_X,
      DualRing.fst_mk, DualRing.snd_mk]
    simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.derivative_X, mul_one]
    ring

end Polynomial

section Laurent

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]

/-- Evaluate a Laurent polynomial at a unit. -/
def laurentEval (u : Tˣ) : S[T;T⁻¹] →ₐ[S] T where
  __ := LaurentPolynomial.eval₂ (algebraMap S T) u
  commutes' s := LaurentPolynomial.eval₂_C _ _ s

@[simp] theorem laurentEval_T (u : Tˣ) (m : ℤ) :
    laurentEval u (LaurentPolynomial.T m : S[T;T⁻¹]) = (u ^ m : Tˣ).val :=
  LaurentPolynomial.eval₂_T _ _ _

end Laurent

/-- Evaluation at field units separates Laurent polynomials over an infinite field. -/
theorem laurentEval_ext {S : Type*} [Field S] [Infinite S] {p q : S[T;T⁻¹]}
    (h : ∀ u : Sˣ, laurentEval u p = laurentEval u q) : p = q := by
  apply sub_eq_zero.mp
  apply Langlands.GroupScheme.GeneralLinear.laurent_eq_zero_of_eval_units
  intro u
  change laurentEval u (p - q) = 0
  rw [map_sub, h u, sub_self]

section Action

variable {k S A W : Type} [Field k] [Field S] [Algebra k S] [Ring A] [Algebra k A]
  [AddCommGroup W] [Module k W] {σ : AlgebraInvolution k A}
  (ρ : σ.AlgebraicRepresentation W) (g : σ.Points S[X])

/-- The point on a polynomial curve at a scalar parameter. -/
abbrev polynomialPoint (s : S) : σ.Points S :=
  σ.pointsMap ((Polynomial.aeval s).restrictScalars k) g

private abbrev actionPolynomial (ℓ : S ⊗[k] W →ₗ[S] S) (v : S ⊗[k] W) : S[X] :=
  coefficient ℓ (ρ.act S[X] g (constantVector v))

private theorem eval_actionPolynomial (ℓ : S ⊗[k] W →ₗ[S] S) (v : S ⊗[k] W) (s : S) :
    (actionPolynomial ρ g ℓ v).eval s = ℓ (ρ.act S (polynomialPoint g s) v) := by
  have h := coefficient_act_map ρ (Polynomial.aeval s) g v ℓ
  simpa only [constantVector_self, coefficient_self, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id]
    using h.symm

variable (X : S ⊗[k] A) (c : S)
  (hX : X + σ.baseChange S X = algebraMap S (S ⊗[k] A) c)
  (hjet : ∀ s, σ.pointsMap ((polynomialJet s).restrictScalars k) g =
    σ.pointsMap (DualRing.inl (R := k)) (polynomialPoint g s) * σ.tangentPoint X c hX)

include hjet in
/-- An additive curve translates its first-order action at zero to every parameter. -/
theorem derivative_actionPolynomial [Infinite S] (ℓ : S ⊗[k] W →ₗ[S] S) (v : S ⊗[k] W) :
    (actionPolynomial ρ g ℓ v).derivative = actionPolynomial ρ g ℓ (ρ.tangentDifferential X c hX v) := by
  apply Polynomial.funext
  intro s
  have h := congrArg (DualRing.snd : DualRing S →ₗ[S] S)
    (coefficient_act_map ρ (polynomialJet s) g v ℓ)
  rw [snd_polynomialJet] at h
  have hconst : (constantVector v : DualRing S ⊗[k] W) = dualIncl W v :=
    rTensor_inl_eq_dualIncl v
  rw [hjet s, _root_.map_mul, LinearEquiv.mul_apply, hconst,
    ρ.act_tangentPoint_dualIncl, map_add, ρ.act_pointsMap_inl_dualIncl, ρ.act_pointsMap_inl_dualEps,
    snd_coefficient, map_add, dualSnd_dualIncl, dualSnd_dualEps, zero_add] at h
  exact h.symm.trans (eval_actionPolynomial ρ g ℓ _ s).symm

include hjet in
/-- A subspace stable under the tangent of an additive algebraic curve is stable under every
point of the curve in characteristic zero. -/
theorem stable_polynomialPoint_of_tangent [CharZero S] (hzero : polynomialPoint g 0 = 1)
    (V : Submodule S (S ⊗[k] W))
    (hV : ∀ v ∈ V, ρ.tangentDifferential X c hX v ∈ V)
    (a : S) (v : S ⊗[k] W) (hv : v ∈ V) : ρ.act S (polynomialPoint g a) v ∈ V := by
  by_contra hn
  obtain ⟨ℓ, hℓ, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hp0 (v' : S ⊗[k] W) (hv' : v' ∈ V) : (actionPolynomial ρ g ℓ v').eval 0 = 0 := by
    rw [eval_actionPolynomial, hzero, _root_.map_one]
    have hmem : ℓ v' ∈ V.map ℓ := Submodule.mem_map_of_mem hv'
    rwa [hm, Submodule.mem_bot] at hmem
  have hp (j : ℕ) (v' : S ⊗[k] W) (hv' : v' ∈ V) :
      ((⇑Polynomial.derivative)^[j] (actionPolynomial ρ g ℓ v')).eval 0 = 0 := by
    induction j generalizing v' with
    | zero => exact hp0 v' hv'
    | succ j ih =>
      rw [Function.iterate_succ_apply, derivative_actionPolynomial ρ g X c hX hjet]
      exact ih _ (hV v' hv')
  have heq : actionPolynomial ρ g ℓ v = 0 := by
    ext j
    have H := Polynomial.coeff_iterate_derivative (k := j) (actionPolynomial ρ g ℓ v) 0
    rw [Polynomial.coeff_zero_eq_eval_zero, hp j v hv, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul] at H
    rw [Polynomial.coeff_zero]
    exact (mul_eq_zero.mp H.symm).resolve_left (by exact_mod_cast j.factorial_ne_zero)
  exact hℓ ((eval_actionPolynomial ρ g ℓ v a).symm.trans (by rw [heq, Polynomial.eval_zero]))

include hjet in
/-- Differentiation at zero preserves each subspace stable under all scalar points of the curve. -/
theorem stable_tangent_of_polynomialPoint [Infinite S] (hzero : polynomialPoint g 0 = 1)
    (V : Submodule S (S ⊗[k] W)) (hV : ∀ a v, v ∈ V → ρ.act S (polynomialPoint g a) v ∈ V)
    (v : S ⊗[k] W) (hv : v ∈ V) : ρ.tangentDifferential X c hX v ∈ V := by
  by_contra hn
  obtain ⟨ℓ, hℓ, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hp : actionPolynomial ρ g ℓ v = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro a
    rw [eval_actionPolynomial]
    have hmem : ℓ (ρ.act S (polynomialPoint g a) v) ∈ V.map ℓ :=
      Submodule.mem_map_of_mem (hV a v hv)
    rwa [hm, Submodule.mem_bot] at hmem
  have heq := congrArg (Polynomial.eval (0 : S)) (derivative_actionPolynomial ρ g X c hX hjet ℓ v)
  rw [hp, map_zero, Polynomial.eval_zero, eval_actionPolynomial, hzero, _root_.map_one] at heq
  exact hℓ heq.symm

include hjet in
/-- A linear map commuting with the action along the curve commutes with its tangent. -/
theorem commute_tangent_of_polynomialPoint [Infinite S] (hzero : polynomialPoint g 0 = 1)
    (T : Module.End S (S ⊗[k] W))
    (hT : ∀ a v, T (ρ.act S (polynomialPoint g a) v) = ρ.act S (polynomialPoint g a) (T v))
    (v : S ⊗[k] W) :
    T (ρ.tangentDifferential X c hX v) = ρ.tangentDifferential X c hX (T v) := by
  by_contra hn
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero S (sub_ne_zero.mpr hn)
  have hp : actionPolynomial ρ g (ℓ.comp T) v = actionPolynomial ρ g ℓ (T v) := by
    apply Polynomial.funext
    intro a
    simp only [eval_actionPolynomial, LinearMap.comp_apply, hT]
  have heq := congrArg (fun p : S[X] => p.derivative.eval 0) hp
  simp only [derivative_actionPolynomial ρ g X c hX hjet, eval_actionPolynomial, hzero,
    _root_.map_one, LinearMap.comp_apply] at heq
  exact hℓ ((map_sub ℓ _ _).trans (sub_eq_zero.mpr heq))

end Action

end AlgebraicCurve

end Langlands.Shimura
