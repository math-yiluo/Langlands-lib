import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist

/-! # The central double twist: the counit and comultiplication are algebra maps

For a commutative ring `R`, an additive commutative group `M`, a commutative `R`-Hopf algebra
`H`, a central bialgebra homomorphism `r : H → R[M]`, a finite group `E` and twisting data
`D : DoubleTwistDatum R M E`, this module proves `DoubleTwistBialgebraStatement`: the twisted
counit `ε(F) = ε_H(F(1))` and the twisted comultiplication
`Δ F = ∑_{e₁, e₂} ∑_m σ_m(e₁, e₂) (ι_{e₁} ⊗ ι_{e₂}) Δ_H(F(e₁ e₂)_m)` of
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist` are unital and multiplicative for the
twisted product `(F ⋆ G)(e) = ∑_{a, b} τ_e(a, b) F(e)_a G(e)_b`.

* `DoubleTwistDatum.τ_zero_zero`, `DoubleTwistDatum.σ_zero`: `τ_e(0, 0) = 1` and `σ_0 = 1`.
* `doubleTwistCounit_one`, `doubleTwistCounit_mul`: the counit is unital and, because
  `τ_1 = 1`, multiplicative.
* `map_weightProj_comul`: for central `r` and `x` of weight `a`, both tensor factors of
  `Δ_H x` have weight `a`.
* `map_ofFibre_mul_map_ofFibre_of_ne`, `map_ofFibre_mul_map_ofFibre_of_weight`: products in
  `DoubleTwist r D ⊗ DoubleTwist r D` of elements supported on single pairs of fibres.
* `doubleTwistComul_one`, `doubleTwistComul_mul`: the comultiplication is unital and, for
  central `r`, multiplicative.
* `doubleTwistBialgebra`: the statement `DoubleTwistBialgebraStatement`.

The argument follows the proof of Weissman, *Split metaplectic groups and their L-groups*,
J. reine angew. Math. 696 (2014), Theorem 3.14 (pp. 109–110), in the special case treated by
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`, where the compatibility (Com2) of
Definition 3.12 (p. 109) is the field `DoubleTwistDatum.compat`.
-/

noncomputable section

universe u v w x

open TensorProduct

namespace Langlands.RingTheory.GroupAlgebraComodule

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] {H : Type w} [CommRing H]
  [HopfAlgebra R H] {r : H →ₐc[R] AddMonoidAlgebra R M} {E : Type x} [Group E]
  {D : DoubleTwistDatum R M E}

section Counit

/-- The twisted counit is unital. -/
theorem doubleTwistCounit_one : doubleTwistCounit r D 1 = 1 := by
  rw [doubleTwistCounit, LinearMap.comp_apply, evalFibre_one, Bialgebra.counit_one]

/-- The twisted counit is multiplicative: in the fibre over `1` the twisted product is the
product of `H`, because `τ_1 = 1`. -/
theorem doubleTwistCounit_mul (F G : DoubleTwist r D) :
    doubleTwistCounit r D (F * G) = doubleTwistCounit r D F * doubleTwistCounit r D G := by
  simp only [doubleTwistCounit, LinearMap.comp_apply, evalFibre_mul, D.τ_one, Units.val_one]
  rw [twistMul_one_cocycle (isComodule_coaction r), Bialgebra.counit_mul]

end Counit

/-- If `r` is central and `x` has weight `a`, then projecting both tensor factors of `Δ_H x` to
weight `a` does not change it. -/
theorem map_weightProj_comul (hr : IsCentral r) {a : M} {x : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap a) :
    TensorProduct.map (weightProj (coaction r).toLinearMap a)
        (weightProj (coaction r).toLinearMap a) (Coalgebra.comul x) = Coalgebra.comul x := by
  classical
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, lTensor_weightProj_comul hr hx]
  simp [rTensor_weightProj_comul hx]

variable [DecidableEq E]

section Products

/-- A product of elements supported on the pairs of fibres `(e₁, e₂)` and `(e₁', e₂')` vanishes
when the pairs differ. -/
theorem map_ofFibre_mul_map_ofFibre_of_ne {e₁ e₂ e₁' e₂' : E} (h : e₁ ≠ e₁' ∨ e₂ ≠ e₂')
    (t s : H ⊗[R] H) :
    TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) t *
      TensorProduct.map (ofFibre r D e₁') (ofFibre r D e₂') s = 0 := by
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, add_mul, h₁, h₂, add_zero]
  | tmul p q =>
    induction s with
    | add s₁ s₂ h₁ h₂ => rw [map_add, mul_add, h₁, h₂, add_zero]
    | tmul p' q' =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rcases h with h | h
      · rw [ofFibre_mul_ofFibre_of_ne r D h, TensorProduct.zero_tmul]
      · rw [ofFibre_mul_ofFibre_of_ne r D h, TensorProduct.tmul_zero]

/-- If both tensor factors of `t` have weight `a` and both tensor factors of `s` have weight
`b`, then the product of their images in the fibres `(e₁, e₂)` is the image of `t s`
multiplied by `τ_{e₁}(a, b) τ_{e₂}(a, b)`. -/
theorem map_ofFibre_mul_map_ofFibre_of_weight (e₁ e₂ : E) {a b : M} {t s : H ⊗[R] H}
    (ht : TensorProduct.map (weightProj (coaction r).toLinearMap a)
      (weightProj (coaction r).toLinearMap a) t = t)
    (hs : TensorProduct.map (weightProj (coaction r).toLinearMap b)
      (weightProj (coaction r).toLinearMap b) s = s) :
    TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) t *
        TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) s =
      ((D.τ e₁ a b : R) * D.τ e₂ a b) •
        TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) (t * s) := by
  have hζ := isComodule_coaction r
  set P := weightProj (coaction r).toLinearMap
  set ι := TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂)
  suffices key : ∀ t s : H ⊗[R] H,
      ι (TensorProduct.map (P a) (P a) t) * ι (TensorProduct.map (P b) (P b) s) =
        ((D.τ e₁ a b : R) * D.τ e₂ a b) •
          ι (TensorProduct.map (P a) (P a) t * TensorProduct.map (P b) (P b) s) by
    have h := key t s
    rwa [ht, hs] at h
  intro t s
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, add_mul, h₁, h₂, add_mul, map_add, smul_add]
  | tmul p q =>
    induction s with
    | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, mul_add, h₁, h₂, mul_add, map_add, smul_add]
    | tmul p' q' =>
      simp only [ι, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ofFibre_mul_ofFibre_same]
      rw [twistMul_of_mem (weightProj_mem hζ a p) (weightProj_mem hζ b p'),
        twistMul_of_mem (weightProj_mem hζ a q) (weightProj_mem hζ b q'), map_smul, map_smul,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

end Products

variable [Fintype E]

section Comul

/-- The twisted comultiplication is unital: `1` has weight `0` in every fibre and
`σ_0 = 1`. -/
theorem doubleTwistComul_one : doubleTwistComul r D 1 = 1 := by
  have h1 : ∀ e₁ e₂ : E,
      weightScale (coaction r).toLinearMap (fun m => (D.σ m e₁ e₂ : R)) 1 = 1 := by
    intro e₁ e₂
    rw [weightScale_of_mem _ _ (one_mem_weightSubmodule (coaction r)), D.σ_zero, Units.val_one,
      one_smul]
  conv_rhs => rw [Algebra.TensorProduct.one_def, one_eq_sum_ofFibre r D, TensorProduct.sum_tmul]
  simp only [doubleTwistComul, LinearMap.sum_apply, LinearMap.comp_apply, evalFibre_one, h1,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    TensorProduct.tmul_sum]

/-- The comultiplication of `ι_e x * ι_{e'} y` for `x` of weight `a` and `y` of weight `b`. If
`e ≠ e'` both sides vanish. If `e = e'`, the summands indexed by `e₁` agree by the
compatibility `σ_{a+b}(e₁, e₂) τ_e(a, b) = σ_a(e₁, e₂) σ_b(e₁, e₂) τ_{e₁}(a, b) τ_{e₂}(a, b)`
with `e₂ = e₁⁻¹ e`. -/
theorem doubleTwistComul_ofFibre_mul_ofFibre_of_mem (hr : IsCentral r) (e e' : E) {a b : M}
    {x y : H} (hx : x ∈ weightSubmodule (coaction r).toLinearMap a)
    (hy : y ∈ weightSubmodule (coaction r).toLinearMap b) :
    doubleTwistComul r D (ofFibre r D e x * ofFibre r D e' y) =
      doubleTwistComul r D (ofFibre r D e x) * doubleTwistComul r D (ofFibre r D e' y) := by
  rw [doubleTwistComul_ofFibre_of_mem r D e hx, doubleTwistComul_ofFibre_of_mem r D e' hy,
    Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm]
  by_cases he : e = e'
  · subst he
    rw [ofFibre_mul_ofFibre_same, twistMul_of_mem hx hy, map_smul, map_smul,
      doubleTwistComul_ofFibre_of_mem r D e (mul_mem_weightSubmodule _ hx hy), Finset.smul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_eq_single e₁]
    · rw [map_ofFibre_mul_map_ofFibre_of_weight e₁ (e₁⁻¹ * e) (map_weightProj_comul hr hx)
        (map_weightProj_comul hr hy), ← Bialgebra.comul_mul, smul_smul, smul_smul]
      congr 1
      have h := congrArg Units.val (D.compat a b e₁ (e₁⁻¹ * e))
      rw [mul_inv_cancel_left] at h
      simp only [Units.val_mul] at h
      rw [mul_comm (D.τ e a b : R), h]
      ring
    · intro e₁' _ hne
      rw [map_ofFibre_mul_map_ofFibre_of_ne (Or.inl (Ne.symm hne)), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ofFibre_mul_ofFibre_of_ne r D he, map_zero]
    refine (Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₁' _ => ?_).symm
    rw [map_ofFibre_mul_map_ofFibre_of_ne, smul_zero]
    by_cases h₁ : e₁ = e₁'
    · subst h₁
      exact Or.inr fun h => he (mul_left_cancel h)
    · exact Or.inl h₁

/-- The comultiplication is multiplicative on elements supported on single fibres. -/
theorem doubleTwistComul_ofFibre_mul_ofFibre (hr : IsCentral r) (e e' : E) (x y : H) :
    doubleTwistComul r D (ofFibre r D e x * ofFibre r D e' y) =
      doubleTwistComul r D (ofFibre r D e x) * doubleTwistComul r D (ofFibre r D e' y) := by
  have hζ := isComodule_coaction r
  revert y
  refine induction_on_weights hζ
    (P := fun x => ∀ y, doubleTwistComul r D (ofFibre r D e x * ofFibre r D e' y) =
      doubleTwistComul r D (ofFibre r D e x) * doubleTwistComul r D (ofFibre r D e' y))
    (fun y => by simp) (fun x₁ x₂ h₁ h₂ y => by simp only [map_add, add_mul, h₁, h₂])
    (fun a x hx y => ?_) x
  refine induction_on_weights hζ
    (P := fun y => doubleTwistComul r D (ofFibre r D e x * ofFibre r D e' y) =
      doubleTwistComul r D (ofFibre r D e x) * doubleTwistComul r D (ofFibre r D e' y))
    (by simp) (fun y₁ y₂ h₁ h₂ => by simp only [map_add, mul_add, h₁, h₂])
    (fun b y hy => ?_) y
  exact doubleTwistComul_ofFibre_mul_ofFibre_of_mem hr e e' hx hy

/-- For central `r`, the twisted comultiplication is multiplicative. -/
theorem doubleTwistComul_mul (hr : IsCentral r) (F G : DoubleTwist r D) :
    doubleTwistComul r D (F * G) = doubleTwistComul r D F * doubleTwistComul r D G := by
  calc doubleTwistComul r D (F * G)
      = doubleTwistComul r D ((∑ e, ofFibre r D e (evalFibre r D e F)) *
          ∑ e', ofFibre r D e' (evalFibre r D e' G)) := by
        rw [sum_ofFibre_evalFibre, sum_ofFibre_evalFibre]
    _ = ∑ e, ∑ e', doubleTwistComul r D (ofFibre r D e (evalFibre r D e F)) *
          doubleTwistComul r D (ofFibre r D e' (evalFibre r D e' G)) := by
        simp only [Finset.sum_mul_sum, map_sum, doubleTwistComul_ofFibre_mul_ofFibre hr]
    _ = doubleTwistComul r D (∑ e, ofFibre r D e (evalFibre r D e F)) *
          doubleTwistComul r D (∑ e', ofFibre r D e' (evalFibre r D e' G)) := by
        simp only [map_sum, Finset.sum_mul_sum]
    _ = doubleTwistComul r D F * doubleTwistComul r D G := by
        rw [sum_ofFibre_evalFibre, sum_ofFibre_evalFibre]

end Comul

/-- For a central bialgebra homomorphism `r : H → R[M]` and twisting data `D`, the twisted
comultiplication and counit are unital and multiplicative for the twisted product. -/
theorem doubleTwistBialgebra : DoubleTwistBialgebraStatement.{u, v, w, x} := by
  intro R _ M _ H _ _ E _ _ _ r hr D
  exact ⟨doubleTwistCounit_one, doubleTwistCounit_mul, doubleTwistComul_one,
    doubleTwistComul_mul hr⟩

end Langlands.RingTheory.GroupAlgebraComodule
