import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist

/-! # The antipode axioms of the central double twist

For a central bialgebra homomorphism `r : H → R[M]` and twisting data `D`, the theorem
`doubleTwistAntipodeStatement` proves both antipode axioms for `doubleTwistAntipode r D`
with respect to the twisted product and comultiplication of `DoubleTwist r D`.

When `z` has weight `a`, the formula `w ⋆_τ z = ∑_b τ(b - a, a) (w z)_b` expresses the
twisted product with `z` as the untwisted product followed by a rescaling of the weight
components. For `x` of weight `a`, centrality lets us project the second tensor factor
of `Δ x` to weight `a`. The antipode law of `H` then gives
`∑ S(x') ⋆_τ x'' = τ(-a, a) ε(x) 1` because `ε(x) 1` has weight `0`.
-/

noncomputable section

universe u v w x

open TensorProduct

namespace Langlands.RingTheory.GroupAlgebraComodule

variable {R : Type u} [CommRing R] {M : Type v}

section WeightScale

variable {V : Type w} [AddCommGroup V] [Module R V] {ζ : V →ₗ[R] AddMonoidAlgebra R M ⊗[R] V}

/-- Rescaling the components after projecting to the weight `a` multiplies by `c(a)`. -/
theorem weightScale_comp_weightProj (hζ : IsComodule ζ) (c : M → R) (a : M) :
    weightScale ζ c ∘ₗ weightProj ζ a = c a • weightProj ζ a :=
  LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, LinearMap.smul_apply, weightScale_of_mem _ _ (weightProj_mem hζ a y)]

end WeightScale

section TwistMul

variable [AddCommGroup M] {A : Type w} [Ring A] [Algebra R A]
  {ζ : A →ₐ[R] AddMonoidAlgebra R M ⊗[R] A}

/-- If `z` has weight `a`, then `w ⋆_σ z = ∑_b σ(b - a, a) (w z)_b`. -/
theorem twistMul_eq_weightScale_mul_of_mem_right (hζ : IsComodule ζ.toLinearMap)
    (σ : M → M → R) {a : M} {z : A} (hz : z ∈ weightSubmodule ζ.toLinearMap a) (w : A) :
    twistMul ζ σ w z = weightScale ζ.toLinearMap (fun b => σ (b - a) a) (w * z) := by
  refine induction_on_weights hζ
    (P := fun w => twistMul ζ σ w z = weightScale ζ.toLinearMap (fun b => σ (b - a) a) (w * z))
    (by simp) (fun w₁ w₂ h₁ h₂ => by rw [map_add, LinearMap.add_apply, h₁, h₂, add_mul, map_add])
    (fun m w hw => ?_) w
  rw [twistMul_of_mem hw hz, weightScale_of_mem _ _ (mul_mem_weightSubmodule ζ hw hz),
    add_sub_cancel_right]

/-- If `y` has weight `a`, then `y ⋆_σ w = ∑_b σ(a, b - a) (y w)_b`. -/
theorem twistMul_eq_weightScale_mul_of_mem_left (hζ : IsComodule ζ.toLinearMap)
    (σ : M → M → R) {a : M} {y : A} (hy : y ∈ weightSubmodule ζ.toLinearMap a) (w : A) :
    twistMul ζ σ y w = weightScale ζ.toLinearMap (fun b => σ a (b - a)) (y * w) := by
  refine induction_on_weights hζ
    (P := fun w => twistMul ζ σ y w = weightScale ζ.toLinearMap (fun b => σ a (b - a)) (y * w))
    (by simp) (fun w₁ w₂ h₁ h₂ => by rw [map_add, h₁, h₂, mul_add, map_add])
    (fun m w hw => ?_) w
  rw [twistMul_of_mem hy hw, weightScale_of_mem _ _ (mul_mem_weightSubmodule ζ hy hw),
    add_sub_cancel_left]

/-- The twisted product of a tensor whose second factor has weight `a` is the rescaled
untwisted product. -/
theorem lift_twistMul_map_weightProj_right (hζ : IsComodule ζ.toLinearMap) (σ : M → M → R)
    (a : M) (f : A →ₗ[R] A) (t : A ⊗[R] A) :
    TensorProduct.lift (twistMul ζ σ) (TensorProduct.map f (weightProj ζ.toLinearMap a) t) =
      weightScale ζ.toLinearMap (fun b => σ (b - a) a)
        (LinearMap.mul' R A (TensorProduct.map f (weightProj ζ.toLinearMap a) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul y z =>
    rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mul'_apply,
      twistMul_eq_weightScale_mul_of_mem_right hζ σ (weightProj_mem hζ a z)]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The twisted product of a tensor whose first factor has weight `a` is the rescaled
untwisted product. -/
theorem lift_twistMul_map_weightProj_left (hζ : IsComodule ζ.toLinearMap) (σ : M → M → R)
    (a : M) (f : A →ₗ[R] A) (t : A ⊗[R] A) :
    TensorProduct.lift (twistMul ζ σ) (TensorProduct.map (weightProj ζ.toLinearMap a) f t) =
      weightScale ζ.toLinearMap (fun b => σ a (b - a))
        (LinearMap.mul' R A (TensorProduct.map (weightProj ζ.toLinearMap a) f t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul y z =>
    rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mul'_apply,
      twistMul_eq_weightScale_mul_of_mem_left hζ σ (weightProj_mem hζ a y)]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end TwistMul

section Hopf

variable [AddCommGroup M] {H : Type w} [CommRing H] [HopfAlgebra R H]
  {r : H →ₐc[R] AddMonoidAlgebra R M}

/-- For `x` of weight `a`, `Δ x` is fixed by projection of the first factor to weight `a`. -/
theorem rTensor_weightProj_comul_self {a : M} {x : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap a) :
    (weightProj (coaction r).toLinearMap a).rTensor H (Coalgebra.comul x) =
      Coalgebra.comul x := by
  classical
  rw [rTensor_weightProj_comul hx, ite_eq_left rfl]

/-- For central `r` and `x` of weight `a`, `Δ x` is fixed by projection of the second factor
to weight `a`. -/
theorem lTensor_weightProj_comul_self (hr : IsCentral r) {a : M} {x : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap a) :
    (weightProj (coaction r).toLinearMap a).lTensor H (Coalgebra.comul x) =
      Coalgebra.comul x := by
  classical
  rw [lTensor_weightProj_comul hr hx, ite_eq_left rfl]

theorem rTensor_weightScale_comul (c : M → R) {a : M} {x : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap a) :
    (weightScale (coaction r).toLinearMap c).rTensor H (Coalgebra.comul x) =
      c a • Coalgebra.comul x := by
  conv_lhs => rw [← rTensor_weightProj_comul_self hx]
  rw [← LinearMap.rTensor_comp_apply, weightScale_comp_weightProj (isComodule_coaction r),
    LinearMap.rTensor_smul, LinearMap.smul_apply, rTensor_weightProj_comul_self hx]

theorem lTensor_weightScale_comul (hr : IsCentral r) (c : M → R) {a : M} {x : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap a) :
    (weightScale (coaction r).toLinearMap c).lTensor H (Coalgebra.comul x) =
      c a • Coalgebra.comul x := by
  conv_lhs => rw [← lTensor_weightProj_comul_self hr hx]
  rw [← LinearMap.lTensor_comp_apply, weightScale_comp_weightProj (isComodule_coaction r),
    LinearMap.lTensor_smul, LinearMap.smul_apply, lTensor_weightProj_comul_self hr hx]

/-- For `x` of weight `a`, the first twisted antipode law of `H` is
`∑ S(c ⋅ x') ⋆_τ x'' = c(a) ε(x) τ(-a, a) 1`. -/
theorem lift_twistMul_rTensor_antipode_comul (hr : IsCentral r) (τ : M → M → R) (c : M → R)
    {a : M} {x : H} (hx : x ∈ weightSubmodule (coaction r).toLinearMap a) :
    TensorProduct.lift (twistMul (coaction r) τ)
        ((HopfAlgebra.antipode R ∘ₗ weightScale (coaction r).toLinearMap c).rTensor H
          (Coalgebra.comul x)) =
      (c a * (Coalgebra.counit x * τ (-a) a)) • (1 : H) := by
  have hmap : TensorProduct.map (HopfAlgebra.antipode R) (weightProj (coaction r).toLinearMap a)
      (Coalgebra.comul x) = (HopfAlgebra.antipode R).rTensor H (Coalgebra.comul x) := by
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
      lTensor_weightProj_comul_self hr hx]
  rw [LinearMap.rTensor_comp_apply, rTensor_weightScale_comul c hx, map_smul, map_smul, ← hmap,
    lift_twistMul_map_weightProj_right (isComodule_coaction r), hmap,
    HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    weightScale_of_mem _ _ (one_mem_weightSubmodule (coaction r))]
  simp only [zero_sub, smul_smul]

/-- For `x` of weight `a`, the second twisted antipode law of `H` is
`∑ x' ⋆_τ S(c ⋅ x'') = c(a) ε(x) τ(a, -a) 1`. -/
theorem lift_twistMul_lTensor_antipode_comul (hr : IsCentral r) (τ : M → M → R) (c : M → R)
    {a : M} {x : H} (hx : x ∈ weightSubmodule (coaction r).toLinearMap a) :
    TensorProduct.lift (twistMul (coaction r) τ)
        ((HopfAlgebra.antipode R ∘ₗ weightScale (coaction r).toLinearMap c).lTensor H
          (Coalgebra.comul x)) =
      (c a * (Coalgebra.counit x * τ a (-a))) • (1 : H) := by
  have hmap : TensorProduct.map (weightProj (coaction r).toLinearMap a) (HopfAlgebra.antipode R)
      (Coalgebra.comul x) = (HopfAlgebra.antipode R).lTensor H (Coalgebra.comul x) := by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, rTensor_weightProj_comul_self hx]
  rw [LinearMap.lTensor_comp_apply, lTensor_weightScale_comul hr c hx, map_smul, map_smul,
    ← hmap, lift_twistMul_map_weightProj_left (isComodule_coaction r), hmap,
    HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    weightScale_of_mem _ _ (one_mem_weightSubmodule (coaction r))]
  simp only [zero_sub, smul_smul]

end Hopf

section Scalars

variable [AddCommGroup M] {E : Type x} [Group E]

/-- The cocycle identity at `(e, e⁻¹, e)` gives `σ_m(e, e⁻¹) = σ_m(e⁻¹, e)`. -/
theorem DoubleTwistDatum.σ_inv_comm (D : DoubleTwistDatum R M E) (m : M) (e : E) :
    D.σ m e e⁻¹ = D.σ m e⁻¹ e := by
  have h := D.σ_cocycle m e e⁻¹ e
  rwa [mul_inv_cancel, inv_mul_cancel, D.σ_one_left, D.σ_one_right, mul_one, mul_one] at h

theorem units_mul_inv_mul_mul (s t : Rˣ) (c : R) :
    (s : R) * (((s * t)⁻¹ : Rˣ) * (c * t)) = c := by
  have h : (s : R) * (((s * t)⁻¹ : Rˣ) * t) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, mul_left_comm, inv_mul_cancel, Units.val_one]
  rw [mul_left_comm _ c, mul_left_comm _ c, h, mul_one]

end Scalars

section DoubleTwist

variable [AddCommGroup M] {H : Type w} [CommRing H] [HopfAlgebra R H]
  (r : H →ₐc[R] AddMonoidAlgebra R M) {E : Type x} [Group E] (D : DoubleTwistDatum R M E)
  [DecidableEq E] [Fintype E]

/-- The antipode maps the fibre over `e` to the fibre over `e⁻¹`. -/
theorem doubleTwistAntipode_ofFibre (e : E) (y : H) :
    doubleTwistAntipode r D (ofFibre r D e y) =
      ofFibre r D e⁻¹ (HopfAlgebra.antipode R
        (weightScale (coaction r).toLinearMap (fun m => (D.antipodeScalar m e⁻¹ : R)) y)) := by
  rw [doubleTwistAntipode, LinearMap.sum_apply, Finset.sum_eq_single e⁻¹]
  · simp only [LinearMap.comp_apply, inv_inv, evalFibre_ofFibre_same]
  · intro f _ hf
    have hne : e ≠ f⁻¹ := fun h => hf (by rw [h, inv_inv])
    simp only [LinearMap.comp_apply, evalFibre_ofFibre_of_ne r D hne, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul'_rTensor_antipode_map_ofFibre (f g : E) (t : H ⊗[R] H) :
    LinearMap.mul' R (DoubleTwist r D) ((doubleTwistAntipode r D).rTensor (DoubleTwist r D)
        (TensorProduct.map (ofFibre r D f) (ofFibre r D g) t)) =
      if f⁻¹ = g then
        ofFibre r D g (TensorProduct.lift (twistMul (coaction r) fun a b => (D.τ g a b : R))
          ((HopfAlgebra.antipode R ∘ₗ weightScale (coaction r).toLinearMap
            (fun m => (D.antipodeScalar m g : R))).rTensor H t))
      else 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul y z =>
    rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      doubleTwistAntipode_ofFibre]
    split_ifs with h
    · subst h
      rw [ofFibre_mul_ofFibre_same, LinearMap.rTensor_tmul, TensorProduct.lift.tmul,
        LinearMap.comp_apply]
    · exact ofFibre_mul_ofFibre_of_ne r D h _ _
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
    split_ifs <;> simp only [map_add, add_zero]

theorem mul'_lTensor_antipode_map_ofFibre (f g : E) (t : H ⊗[R] H) :
    LinearMap.mul' R (DoubleTwist r D) ((doubleTwistAntipode r D).lTensor (DoubleTwist r D)
        (TensorProduct.map (ofFibre r D f) (ofFibre r D g) t)) =
      if f = g⁻¹ then
        ofFibre r D f (TensorProduct.lift (twistMul (coaction r) fun a b => (D.τ f a b : R))
          ((HopfAlgebra.antipode R ∘ₗ weightScale (coaction r).toLinearMap
            (fun m => (D.antipodeScalar m f : R))).lTensor H t))
      else 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul y z =>
    rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      doubleTwistAntipode_ofFibre]
    split_ifs with h
    · subst h
      rw [ofFibre_mul_ofFibre_same, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
        LinearMap.comp_apply]
    · exact ofFibre_mul_ofFibre_of_ne r D h _ _
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
    split_ifs <;> simp only [map_add, add_zero]

/-- Two linear maps out of `DoubleTwist r D` agree if they agree on the homogeneous elements of
each fibre. -/
theorem DoubleTwist.linearMap_ext_ofFibre {N : Type*} [AddCommGroup N] [Module R N]
    {L₁ L₂ : DoubleTwist r D →ₗ[R] N}
    (h : ∀ (e : E) (a : M) (y : H), y ∈ weightSubmodule (coaction r).toLinearMap a →
      L₁ (ofFibre r D e y) = L₂ (ofFibre r D e y)) : L₁ = L₂ := by
  refine LinearMap.ext fun F => ?_
  rw [← sum_ofFibre_evalFibre r D F, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact induction_on_weights (isComodule_coaction r)
    (P := fun y => L₁ (ofFibre r D e y) = L₂ (ofFibre r D e y)) (by simp)
    (fun y₁ y₂ h₁ h₂ => by simp only [map_add, h₁, h₂]) (fun a y hy => h e a y hy) _

variable {r}

theorem mul_antipode_rTensor_comul_ofFibre (hr : IsCentral r) (e : E) {a : M} {y : H}
    (hy : y ∈ weightSubmodule (coaction r).toLinearMap a) :
    LinearMap.mul' R (DoubleTwist r D) ((doubleTwistAntipode r D).rTensor (DoubleTwist r D)
        (doubleTwistComul r D (ofFibre r D e y))) =
      Algebra.linearMap R (DoubleTwist r D) (doubleTwistCounit r D (ofFibre r D e y)) := by
  rw [doubleTwistComul_ofFibre_of_mem r D e hy, doubleTwistCounit_ofFibre, map_sum, map_sum]
  simp only [map_smul, mul'_rTensor_antipode_map_ofFibre]
  split_ifs with he
  · subst he
    simp only [mul_one, ite_eq_left]
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, one_eq_sum_ofFibre,
      Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.inv E) _ _ fun e₁ => ?_
    rw [Equiv.inv_apply, lift_twistMul_rTensor_antipode_comul hr _ _ hy, map_smul, smul_smul,
      DoubleTwistDatum.antipodeScalar, inv_inv, units_mul_inv_mul_mul]
  · rw [map_zero]
    refine Finset.sum_eq_zero fun e₁ _ => ?_
    rw [ite_eq_right, smul_zero]
    intro h
    exact he (by simpa using h)

theorem mul_antipode_lTensor_comul_ofFibre (hr : IsCentral r) (e : E) {a : M} {y : H}
    (hy : y ∈ weightSubmodule (coaction r).toLinearMap a) :
    LinearMap.mul' R (DoubleTwist r D) ((doubleTwistAntipode r D).lTensor (DoubleTwist r D)
        (doubleTwistComul r D (ofFibre r D e y))) =
      Algebra.linearMap R (DoubleTwist r D) (doubleTwistCounit r D (ofFibre r D e y)) := by
  rw [doubleTwistComul_ofFibre_of_mem r D e hy, doubleTwistCounit_ofFibre, map_sum, map_sum]
  simp only [map_smul, mul'_lTensor_antipode_map_ofFibre]
  split_ifs with he
  · subst he
    simp only [mul_one, inv_inv, ite_eq_left]
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, one_eq_sum_ofFibre,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    have hτ : D.τ e₁ a (-a) = D.τ e₁ (-a) a :=
      Units.ext ((D.isSymmetricCocycle_τ e₁).symm a (-a))
    rw [lift_twistMul_lTensor_antipode_comul hr _ _ hy, map_smul, smul_smul,
      DoubleTwistDatum.antipodeScalar, hτ, D.σ_inv_comm, units_mul_inv_mul_mul]
  · rw [map_zero]
    refine Finset.sum_eq_zero fun e₁ _ => ?_
    rw [ite_eq_right, smul_zero]
    intro h
    exact he (by simpa using h)

/-- For a central `r`, the twisted antipode satisfies the antipode axioms. -/
theorem isDoubleTwistAntipode_of_isCentral (hr : IsCentral r) : IsDoubleTwistAntipode r D where
  mul_antipode_rTensor_comul := DoubleTwist.linearMap_ext_ofFibre r D fun e _ _ hy => by
    simp only [LinearMap.comp_apply]
    exact mul_antipode_rTensor_comul_ofFibre D hr e hy
  mul_antipode_lTensor_comul := DoubleTwist.linearMap_ext_ofFibre r D fun e _ _ hy => by
    simp only [LinearMap.comp_apply]
    exact mul_antipode_lTensor_comul_ofFibre D hr e hy

end DoubleTwist

/-- `DoubleTwistAntipodeStatement` holds. -/
theorem doubleTwistAntipodeStatement : DoubleTwistAntipodeStatement.{u, v, w, x} := by
  intro R _ M _ H _ _ E _ _ _ r hr D
  exact isDoubleTwistAntipode_of_isCentral D hr

end Langlands.RingTheory.GroupAlgebraComodule
