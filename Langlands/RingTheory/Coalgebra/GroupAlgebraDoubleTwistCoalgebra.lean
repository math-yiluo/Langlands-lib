import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist

/-! # The coalgebra axioms for the central double twist

For a commutative ring `R`, an additive commutative group `M`, a commutative Hopf algebra `H`
over `R`, a finite group `E`, a central bialgebra homomorphism `r : H → R[M]` and twisting data
`D : DoubleTwistDatum R M E`, the comultiplication `doubleTwistComul r D` and the counit
`doubleTwistCounit r D` of `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist` satisfy the
coalgebra axioms (`isDoubleTwistCoalgebra`), which proves `DoubleTwistCoalgebraStatement`
(`doubleTwistCoalgebraStatement`).

All maps are `R`-linear, so it suffices to check the identities on `ι_e x` with `x` of a single
weight `m` (`DoubleTwist.linearMap_ext`). There
`Δ(ι_e x) = ∑_{e₁} σ_m(e₁, e₁⁻¹e) (ι_{e₁} ⊗ ι_{e₁⁻¹e}) Δ_H x`. The counit laws keep only the
summand `e₁ = 1`, resp. `e₁ = e`, and use `σ_m(1, e) = σ_m(e, 1) = 1`. For coassociativity, both
tensor factors of `Δ_H x` have weight `m` (the second one because `r` is central), so the formula
applies again to each factor; the two sides become sums over triples `(f₁, f₂, f₃)` with
`f₁ f₂ f₃ = e` of `(ι_{f₁} ⊗ ι_{f₂} ⊗ ι_{f₃}) (Δ_H ⊗ id) Δ_H x`, with the coefficients
`σ_m(f₁, f₂) σ_m(f₁ f₂, f₃)` and `σ_m(f₂, f₃) σ_m(f₁, f₂ f₃)`, which agree by the cocycle
identity.
-/

noncomputable section

universe u v w x

open TensorProduct

namespace Langlands.RingTheory.GroupAlgebraComodule

section TensorMapSum

variable {R : Type u} [CommRing R]

private theorem tensorMap_sum_left {ι : Type*} {A B C N : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup N] [Module R N]
    (s : Finset ι) (f : ι → A →ₗ[R] B) (g : C →ₗ[R] N) :
    TensorProduct.map (∑ i ∈ s, f i) g = ∑ i ∈ s, TensorProduct.map (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TensorProduct.map_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, TensorProduct.map_add_left, ih]

private theorem tensorMap_sum_right {ι : Type*} {A B C N : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup N] [Module R N]
    (s : Finset ι) (f : A →ₗ[R] B) (g : ι → C →ₗ[R] N) :
    TensorProduct.map f (∑ i ∈ s, g i) = ∑ i ∈ s, TensorProduct.map f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TensorProduct.map_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, TensorProduct.map_add_right, ih]

end TensorMapSum

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] {H : Type w} [CommRing H]
  [HopfAlgebra R H] {r : H →ₐc[R] AddMonoidAlgebra R M} {E : Type x} [Group E] [Fintype E]
  [DecidableEq E] {D : DoubleTwistDatum R M E}

/-- Two linear maps out of `DoubleTwist r D` are equal if they agree on `ι_e x` for every
`e : E` and every `x : H` of a single weight. -/
theorem DoubleTwist.linearMap_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : DoubleTwist r D →ₗ[R] N}
    (h : ∀ (e : E) (m : M) (x : H), x ∈ weightSubmodule (coaction r).toLinearMap m →
      f (ofFibre r D e x) = g (ofFibre r D e x)) : f = g := by
  refine LinearMap.ext fun F => ?_
  rw [← sum_ofFibre_evalFibre r D F, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact induction_on_weights (isComodule_coaction r)
    (P := fun x => f (ofFibre r D e x) = g (ofFibre r D e x)) (by simp)
    (fun x y hx hy => by simp only [map_add, hx, hy]) (fun m x hx => h e m x hx) _

omit [Fintype E] in
/-- The counit restricted to the fibre over `e` is `ε_H` for `e = 1` and `0` otherwise. -/
theorem doubleTwistCounit_comp_ofFibre (e : E) :
    doubleTwistCounit r D ∘ₗ ofFibre r D e =
      if e = 1 then Coalgebra.counit (R := R) (A := H) else 0 := by
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.comp_apply, doubleTwistCounit_ofFibre]
  split_ifs <;> rfl

/-- The first counit law. -/
theorem rTensor_doubleTwistCounit_comp_comul :
    (doubleTwistCounit r D).rTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D =
      TensorProduct.mk R R (DoubleTwist r D) 1 := by
  refine DoubleTwist.linearMap_ext fun e m y hy => ?_
  rw [LinearMap.comp_apply, doubleTwistComul_ofFibre_of_mem r D e hy, map_sum,
    Finset.sum_eq_single (1 : E)]
  · rw [map_smul, LinearMap.rTensor_map, doubleTwistCounit_comp_ofFibre, ite_eq_left rfl,
      D.σ_one_left, Units.val_one, one_smul, inv_one, one_mul,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
      LinearMap.lTensor_tmul, TensorProduct.mk_apply]
  · intro e₁ _ he₁
    rw [map_smul, LinearMap.rTensor_map, doubleTwistCounit_comp_ofFibre, ite_eq_right he₁,
      TensorProduct.map_zero_left, LinearMap.zero_apply, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The second counit law. -/
theorem lTensor_doubleTwistCounit_comp_comul :
    (doubleTwistCounit r D).lTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D =
      (TensorProduct.mk R (DoubleTwist r D) R).flip 1 := by
  refine DoubleTwist.linearMap_ext fun e m y hy => ?_
  rw [LinearMap.comp_apply, doubleTwistComul_ofFibre_of_mem r D e hy, map_sum,
    Finset.sum_eq_single e]
  · rw [map_smul, LinearMap.lTensor_map, inv_mul_cancel, doubleTwistCounit_comp_ofFibre,
      ite_eq_left rfl, D.σ_one_right, Units.val_one, one_smul,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul,
      LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  · intro e₁ _ he₁
    have hne : e₁⁻¹ * e ≠ 1 := fun h => he₁ (inv_mul_eq_one.1 h)
    rw [map_smul, LinearMap.lTensor_map, doubleTwistCounit_comp_ofFibre, ite_eq_right hne,
      TensorProduct.map_zero_right, LinearMap.zero_apply, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- On the weight `m` part, `Δ ∘ ι_e = ∑_f σ_m(f, f⁻¹e) (ι_f ⊗ ι_{f⁻¹e}) ∘ Δ_H`. -/
theorem doubleTwistComul_comp_ofFibre_comp_weightProj (e : E) (m : M) :
    doubleTwistComul r D ∘ₗ ofFibre r D e ∘ₗ weightProj (coaction r).toLinearMap m =
      ∑ f : E, (D.σ m f (f⁻¹ * e) : R) •
        (TensorProduct.map (ofFibre r D f) (ofFibre r D (f⁻¹ * e)) ∘ₗ
          Coalgebra.comul (R := R) (A := H) ∘ₗ weightProj (coaction r).toLinearMap m) := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    doubleTwistComul_ofFibre_of_mem r D e (weightProj_mem (isComodule_coaction r) m z),
    LinearMap.sum_apply]
  rfl

/-- Applying `Δ` to the first factor of `(ι_{e₁} ⊗ ι_{e₂}) Δ_H x` for `x` of weight `m`, then
reassociating. -/
theorem assoc_rTensor_doubleTwistComul_map_comul {m : M} {y : H}
    (hy : y ∈ weightSubmodule (coaction r).toLinearMap m) (e₁ e₂ : E) :
    TensorProduct.assoc R (DoubleTwist r D) (DoubleTwist r D) (DoubleTwist r D)
        ((doubleTwistComul r D).rTensor (DoubleTwist r D)
          (TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) (Coalgebra.comul (R := R) y))) =
      ∑ f : E, (D.σ m f (f⁻¹ * e₁) : R) •
        TensorProduct.map (ofFibre r D f)
          (TensorProduct.map (ofFibre r D (f⁻¹ * e₁)) (ofFibre r D e₂))
          ((Coalgebra.comul (R := R) (A := H)).lTensor H (Coalgebra.comul (R := R) y)) := by
  classical
  have hP : (weightProj (coaction r).toLinearMap m).rTensor H (Coalgebra.comul (R := R) y) =
      Coalgebra.comul (R := R) y := by
    rw [rTensor_weightProj_comul hy m, ite_eq_left rfl]
  have h1 : (doubleTwistComul r D).rTensor (DoubleTwist r D)
      (TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) (Coalgebra.comul (R := R) y)) =
      TensorProduct.map
        (doubleTwistComul r D ∘ₗ ofFibre r D e₁ ∘ₗ weightProj (coaction r).toLinearMap m)
        (ofFibre r D e₂) (Coalgebra.comul (R := R) y) := by
    rw [LinearMap.rTensor_map]
    conv_lhs => rw [← hP]
    rw [LinearMap.map_rTensor, LinearMap.comp_assoc]
  rw [h1, doubleTwistComul_comp_ofFibre_comp_weightProj, tensorMap_sum_left,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, ← Coalgebra.coassoc_apply,
    TensorProduct.map_map_assoc]
  congr 2
  rw [← LinearMap.map_rTensor, LinearMap.rTensor_comp_apply, hP]

/-- Applying `Δ` to the second factor of `(ι_{e₁} ⊗ ι_{e₂}) Δ_H x` for `x` of weight `m`, when
`r` is central. -/
theorem lTensor_doubleTwistComul_map_comul (hr : IsCentral r) {m : M} {y : H}
    (hy : y ∈ weightSubmodule (coaction r).toLinearMap m) (e₁ e₂ : E) :
    (doubleTwistComul r D).lTensor (DoubleTwist r D)
        (TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) (Coalgebra.comul (R := R) y)) =
      ∑ g : E, (D.σ m g (g⁻¹ * e₂) : R) •
        TensorProduct.map (ofFibre r D e₁)
          (TensorProduct.map (ofFibre r D g) (ofFibre r D (g⁻¹ * e₂)))
          ((Coalgebra.comul (R := R) (A := H)).lTensor H (Coalgebra.comul (R := R) y)) := by
  classical
  have hP : (weightProj (coaction r).toLinearMap m).lTensor H (Coalgebra.comul (R := R) y) =
      Coalgebra.comul (R := R) y := by
    rw [lTensor_weightProj_comul hr hy m, ite_eq_left rfl]
  have h1 : (doubleTwistComul r D).lTensor (DoubleTwist r D)
      (TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) (Coalgebra.comul (R := R) y)) =
      TensorProduct.map (ofFibre r D e₁)
        (doubleTwistComul r D ∘ₗ ofFibre r D e₂ ∘ₗ weightProj (coaction r).toLinearMap m)
        (Coalgebra.comul (R := R) y) := by
    rw [LinearMap.lTensor_map]
    conv_lhs => rw [← hP]
    rw [LinearMap.map_lTensor, LinearMap.comp_assoc]
  rw [h1, doubleTwistComul_comp_ofFibre_comp_weightProj, tensorMap_sum_right,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [TensorProduct.map_smul_right, LinearMap.smul_apply]
  congr 1
  rw [← LinearMap.map_lTensor, LinearMap.lTensor_comp_apply, hP]

/-- Coassociativity of the twisted comultiplication when `r` is central. -/
theorem doubleTwistComul_coassoc (hr : IsCentral r) :
    (TensorProduct.assoc R (DoubleTwist r D) (DoubleTwist r D) (DoubleTwist r D)).toLinearMap ∘ₗ
        (doubleTwistComul r D).rTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D =
      (doubleTwistComul r D).lTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D := by
  refine DoubleTwist.linearMap_ext fun e m y hy => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [doubleTwistComul_ofFibre_of_mem r D e hy, map_sum, map_sum, map_sum]
  simp only [map_smul, assoc_rTensor_doubleTwistComul_map_comul hy,
    lTensor_doubleTwistComul_map_comul hr hy, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft f⁻¹) _ _ fun e₁ => ?_
  have h3 : (f⁻¹ * e₁)⁻¹ * (f⁻¹ * e) = e₁⁻¹ * e := by
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  have hc := D.σ_cocycle m f (f⁻¹ * e₁) (e₁⁻¹ * e)
  rw [mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left] at hc
  rw [Equiv.coe_mulLeft, h3]
  congr 1
  rw [mul_comm, ← Units.val_mul, hc, Units.val_mul, mul_comm]

/-- The twisted comultiplication and counit of the central double twist satisfy the coalgebra
axioms. -/
theorem isDoubleTwistCoalgebra (hr : IsCentral r) (D : DoubleTwistDatum R M E) :
    IsDoubleTwistCoalgebra r D where
  coassoc := doubleTwistComul_coassoc hr
  rTensor_counit_comp_comul := rTensor_doubleTwistCounit_comp_comul
  lTensor_counit_comp_comul := lTensor_doubleTwistCounit_comp_comul

/-- Proof of `DoubleTwistCoalgebraStatement`. -/
theorem doubleTwistCoalgebraStatement : DoubleTwistCoalgebraStatement.{u, v, w, x} := by
  intro R _ M _ H _ _ E _ _ _ r hr D
  exact isDoubleTwistCoalgebra hr D

end Langlands.RingTheory.GroupAlgebraComodule
