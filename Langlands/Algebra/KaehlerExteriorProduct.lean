import Langlands.Algebra.KaehlerDifferentialPushout
import Langlands.LinearAlgebra.ExteriorPowerBaseChange
import Langlands.LinearAlgebra.ExteriorPowerProduct

/-! # Relative exterior forms on an affine product -/

noncomputable section

open scoped DirectSum TensorProduct
open KaehlerDifferential TensorProduct.AlgebraTensorModule

namespace Langlands.Algebra

open Langlands.LinearAlgebra.ExteriorPower

variable (R A B P : Type*) [CommRing R] [CommRing A] [CommRing B] [CommRing P]
  [Algebra R A] [Algebra R B] [Algebra R P] [Algebra A P] [Algebra B P]
  [IsScalarTower R A P] [IsScalarTower R B P]
  [h : Algebra.IsPushout R A B P]

private local instance exteriorSwappedPushout : Algebra.IsPushout R B A P := h.symm

section Modules

variable (M N : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]

/-- Tensoring the two extended modules over the pushout gives their external
tensor over the original base ring. -/
def pushoutModuleTensorEquiv :
    (P ⊗[A] M) ⊗[P] (P ⊗[B] N) ≃ₗ[R] M ⊗[R] N :=
  ((cancelBaseChange B P P (P ⊗[A] M) N).restrictScalars R).trans
    (((TensorProduct.congr (Algebra.IsPushout.cancelBaseChange R B A P M)
      (LinearEquiv.refl B N)).restrictScalars R).trans
      (((TensorProduct.comm B (B ⊗[R] M) N).restrictScalars R).trans
        (((cancelBaseChange R B B N M).restrictScalars R).trans
          (TensorProduct.comm R N M))))

@[simp]
lemma pushoutModuleTensorEquiv_symm_tmul (m : M) (n : N) :
    (pushoutModuleTensorEquiv R A B P M N).symm (m ⊗ₜ[R] n) =
      ((1 : P) ⊗ₜ[A] m) ⊗ₜ[P] ((1 : P) ⊗ₜ[B] n) := by
  apply (pushoutModuleTensorEquiv R A B P M N).symm_apply_eq.mpr
  simp [pushoutModuleTensorEquiv]

end Modules

/-- The degree-`n` relative forms of a commutative algebra. -/
abbrev ExteriorForms (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ) :=
  ⋀[A]^n Ω[A⁄R]

/-- Relative forms commute with base change to one factor of a pushout. -/
def relativeExteriorExtension (n : ℕ) :
    P ⊗[B] ExteriorForms R B n ≃ₗ[P] ExteriorForms A P n :=
  (baseChangeEquiv B P Ω[B⁄R] n).trans
    (mapEquiv P _ _ n (tensorKaehlerEquiv R A B P))

@[simp]
lemma relativeExteriorExtension_ιMulti_D (n : ℕ) (v : Fin n → B) :
    relativeExteriorExtension R A B P n
        ((1 : P) ⊗ₜ[B] exteriorPower.ιMulti B n (fun i => D R B (v i))) =
      exteriorPower.ιMulti P n (fun i => D A P (algebraMap B P (v i))) := by
  simp [relativeExteriorExtension, Function.comp_def]

/-- The sum of the two factors' exterior tensors of total form degree `n`. -/
abbrev ExteriorFormProductPieces (n : ℕ) :=
  ⨁ b : Bidegree n, ExteriorForms R A b.1.1 ⊗[R] ExteriorForms R B b.1.2

private def exteriorFormPieceEquiv (p q : ℕ) :
    ExteriorForms R A p ⊗[R] ExteriorForms R B q ≃ₗ[R]
      ExteriorForms B P p ⊗[P] ExteriorForms A P q :=
  (pushoutModuleTensorEquiv R A B P (ExteriorForms R A p) (ExteriorForms R B q)).symm.trans
    ((TensorProduct.congr (relativeExteriorExtension R B A P p)
      (relativeExteriorExtension R A B P q)).restrictScalars R)

/-- Exterior forms on the affine product are the sum of the exterior
tensors from the factors with the given total degree. -/
def kaehlerExteriorProductEquiv (n : ℕ) :
    ExteriorFormProductPieces R A B n ≃ₗ[R] ExteriorForms R P n :=
  (DirectSum.congrLinearEquiv (fun b : Bidegree n => exteriorFormPieceEquiv R A B P b.1.1 b.1.2)).trans
    (((productEquiv P Ω[P⁄B] Ω[P⁄A] n).restrictScalars R).trans
      ((mapEquiv P _ _ n (kaehlerPushoutEquiv R A B P).symm).restrictScalars R))

/-- The exterior product of forms from the two factors in a fixed bidegree. -/
def exteriorFormProduct (p q : ℕ) :
    ExteriorForms R A p ⊗[R] ExteriorForms R B q →ₗ[R] ExteriorForms R P (p + q) :=
  (kaehlerExteriorProductEquiv R A B P (p + q)).toLinearMap.comp
    (DirectSum.lof R (Bidegree (p + q))
      (fun b => ExteriorForms R A b.1.1 ⊗[R] ExteriorForms R B b.1.2) ⟨(p, q), rfl⟩)

private lemma kaehlerExteriorProductEquiv_lof_tmul (p q : ℕ)
    (x : ExteriorForms R A p) (y : ExteriorForms R B q) :
    exteriorFormProduct R A B P p q (x ⊗ₜ[R] y) =
      exteriorPower.map (p + q) (kaehlerPushoutEquiv R A B P).symm.toLinearMap
        (factorWedge P Ω[P⁄B] Ω[P⁄A] p q
          (relativeExteriorExtension R B A P p ((1 : P) ⊗ₜ[A] x) ⊗ₜ[P]
            relativeExteriorExtension R A B P q ((1 : P) ⊗ₜ[B] y))) := by
  simp only [exteriorFormProduct, LinearMap.comp_apply, LinearEquiv.coe_coe,
    kaehlerExteriorProductEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, LinearEquiv.coe_coe]
  change (mapEquiv P _ _ (p + q) (kaehlerPushoutEquiv R A B P).symm)
    (productEquiv P Ω[P⁄B] Ω[P⁄A] (p + q)
      (DirectSum.lof P (Bidegree (p + q))
        (fun b => ExteriorForms B P b.1.1 ⊗[P] ExteriorForms A P b.1.2)
        ⟨(p, q), rfl⟩ (exteriorFormPieceEquiv R A B P p q (x ⊗ₜ[R] y)))) = _
  rw [productEquiv_lof]
  simp [exteriorFormPieceEquiv]

private lemma one_tmul_smul {S C : Type*} [CommRing S] [CommRing C] [Algebra S C]
    {M : Type*} [AddCommGroup M] [Module S M] (s : S) (x : M) :
    (1 : C) ⊗ₜ[S] (s • x) = algebraMap S C s • ((1 : C) ⊗ₜ[S] x) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Scalar extension of each exterior form module along the base of a pushout. -/
def baseChangeExteriorFormsEquiv (n : ℕ) :
    B ⊗[R] ExteriorForms R A n ≃ₗ[B] ExteriorForms B P n :=
  (Algebra.IsPushout.cancelBaseChange R B A P (ExteriorForms R A n)).symm.trans
    ((relativeExteriorExtension R B A P n).restrictScalars B)

/-- Extension of scalars sends a scaled monomial to the pulled-back monomial
with its pulled-back coefficient. -/
lemma baseChangeExteriorFormsEquiv_tmul (n : ℕ) (b : B) (a : A) (v : Fin n → A) :
    baseChangeExteriorFormsEquiv R A B P n
      (b ⊗ₜ[R] (a • exteriorPower.ιMulti A n (fun i => D R A (v i)))) =
      b • (algebraMap A P a • exteriorPower.ιMulti P n (fun i => D B P (algebraMap A P (v i)))) := by
  let x : ExteriorForms R A n := a • exteriorPower.ιMulti A n (fun i => D R A (v i))
  have hb : b ⊗ₜ[R] x = b • ((1 : B) ⊗ₜ[R] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change baseChangeExteriorFormsEquiv R A B P n (b ⊗ₜ[R] x) = _
  rw [hb, (baseChangeExteriorFormsEquiv R A B P n).map_smul]
  congr 1
  simp only [x, baseChangeExteriorFormsEquiv, LinearEquiv.trans_apply,
    Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one, LinearEquiv.restrictScalars_apply]
  rw [one_tmul_smul, map_smul, relativeExteriorExtension_ιMulti_D]

/-- Multiplication by a scalar from either factor becomes multiplication by
its pullback to the product. -/
lemma exteriorFormProduct_smul_tmul_smul (p q : ℕ) (a : A) (b : B)
    (x : ExteriorForms R A p) (y : ExteriorForms R B q) :
    exteriorFormProduct R A B P p q ((a • x) ⊗ₜ[R] (b • y)) =
      (algebraMap A P a * algebraMap B P b) • exteriorFormProduct R A B P p q (x ⊗ₜ[R] y) := by
  rw [kaehlerExteriorProductEquiv_lof_tmul, kaehlerExteriorProductEquiv_lof_tmul,
    one_tmul_smul, one_tmul_smul, map_smul, map_smul, TensorProduct.smul_tmul_smul,
    map_smul, map_smul]

private lemma kaehlerPushoutEquiv_symm_inl_D (a : A) :
    (kaehlerPushoutEquiv R A B P).symm (D B P (algebraMap A P a), 0) =
      D R P (algebraMap A P a) := by
  change relativeDifferentialSection R B A P (D B P (algebraMap A P a)) +
    relativeDifferentialSection R A B P 0 = _
  simp

private lemma kaehlerPushoutEquiv_symm_inr_D (b : B) :
    (kaehlerPushoutEquiv R A B P).symm (0, D A P (algebraMap B P b)) =
      D R P (algebraMap B P b) := by
  change relativeDifferentialSection R B A P 0 +
    relativeDifferentialSection R A B P (D A P (algebraMap B P b)) = _
  simp

/-- Exterior products of derivatives from the factors become the ordered
exterior product of the pulled-back derivatives on the product. -/
lemma exteriorFormProduct_ιMulti_D (p q : ℕ) (a : Fin p → A) (b : Fin q → B) :
    exteriorFormProduct R A B P p q
      (exteriorPower.ιMulti A p (fun i => D R A (a i)) ⊗ₜ[R]
        exteriorPower.ιMulti B q (fun i => D R B (b i))) =
      exteriorPower.ιMulti P (p + q)
        (Fin.append (fun i => D R P (algebraMap A P (a i)))
          (fun i => D R P (algebraMap B P (b i)))) := by
  rw [kaehlerExteriorProductEquiv_lof_tmul, relativeExteriorExtension_ιMulti_D,
    relativeExteriorExtension_ιMulti_D, factorWedge_tmul]
  simp only [exteriorPower.map_apply_ιMulti]
  apply Subtype.ext
  rw [exteriorPower.coe_map]
  change ExteriorAlgebra.map (kaehlerPushoutEquiv R A B P).symm.toLinearMap
    (ExteriorAlgebra.ιMulti P p _ * ExteriorAlgebra.ιMulti P q _) =
    ExteriorAlgebra.ιMulti P (p + q) _
  rw [map_mul, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply congrArg (ExteriorAlgebra.ιMulti P (p + q))
  congr 1
  · funext i
    exact kaehlerPushoutEquiv_symm_inl_D R A B P (a i)
  · funext i
    exact kaehlerPushoutEquiv_symm_inr_D R A B P (b i)

end Langlands.Algebra
