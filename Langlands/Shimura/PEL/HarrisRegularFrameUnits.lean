import Langlands.Shimura.PEL.ScalarExtensionRegular
import Langlands.Shimura.PEL.HarrisRegularPeriod

/-! # Units of scalar-extended regular frames -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL

section ScalarExtension

variable {D V W : Type*} [Ring D] [Algebra ℚ D]
  [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
  [AddCommGroup W] [Module ℚ W] [Module D W] [IsScalarTower ℚ D W]
  (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The scalar extension of a `D`-linear isomorphism is linear for the
tensor algebra acting on both scalar extensions. -/
def scalarExtensionLinearEquiv (f : V ≃ₗ[D] W) :
    letI := scalarExtensionAlgebraModule D V R
    letI := scalarExtensionAlgebraModule D W R
    (R ⊗[ℚ] V) ≃ₗ[D ⊗[ℚ] R] (R ⊗[ℚ] W) := by
  letI := scalarExtensionAlgebraModule D V R
  letI := scalarExtensionAlgebraModule D W R
  let g := LinearEquiv.baseChange ℚ R V W (f.restrictScalars ℚ)
  refine { g.toEquiv with map_add' := g.map_add, map_smul' := fun a x => ?_ }
  change g (a • x) = a • g x
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | tmul d r =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul t v =>
      rw [scalarExtensionAlgebraModule_tmul_smul]
      simp only [g, LinearEquiv.baseChange_tmul, LinearEquiv.restrictScalars_apply]
      rw [scalarExtensionAlgebraModule_tmul_smul, f.map_smul]

@[simp] theorem scalarExtensionLinearEquiv_tmul (f : V ≃ₗ[D] W) (r : R) (v : V) :
    scalarExtensionLinearEquiv R f (r ⊗ₜ[ℚ] v) = r ⊗ₜ[ℚ] f v := rfl

end ScalarExtension

section RegularOperator

variable {A : Type*} [Ring A] [Algebra ℚ A] {R : Type*} [CommRing R] [Algebra ℚ R]

theorem regularOperator_apply
    (Φ : letI := scalarExtensionAlgebraModule A A R
      (R ⊗[ℚ] A) ≃ₗ[A ⊗[ℚ] R] (R ⊗[ℚ] A)) (x : R ⊗[ℚ] A) :
    Φ x = x * Φ 1 := by
  letI := scalarExtensionAlgebraModule A A R
  have h := Φ.map_smul ((Algebra.TensorProduct.comm ℚ A R).symm x) 1
  rw [scalarExtensionRegular_smul, scalarExtensionRegular_smul,
    AlgEquiv.apply_symm_apply, mul_one] at h
  exact h

/-- A left-linear automorphism of the scalar-extended regular module is
right multiplication by its value at one. -/
def regularOperatorUnit
    (Φ : letI := scalarExtensionAlgebraModule A A R
      (R ⊗[ℚ] A) ≃ₗ[A ⊗[ℚ] R] (R ⊗[ℚ] A)) : (R ⊗[ℚ] A)ˣ where
  val := Φ 1
  inv := Φ.symm 1
  val_inv := by
    letI := scalarExtensionAlgebraModule A A R
    rw [← regularOperator_apply Φ.symm (Φ 1), Φ.symm_apply_apply]
  inv_val := by
    letI := scalarExtensionAlgebraModule A A R
    rw [← regularOperator_apply Φ (Φ.symm 1), Φ.apply_symm_apply]

theorem regularOperatorUnit_apply
    (Φ : letI := scalarExtensionAlgebraModule A A R
      (R ⊗[ℚ] A) ≃ₗ[A ⊗[ℚ] R] (R ⊗[ℚ] A)) (x : R ⊗[ℚ] A) :
    Φ x = x * (regularOperatorUnit Φ : R ⊗[ℚ] A) :=
  regularOperator_apply Φ x


/-- A form that is carried by right multiplication by a unit of an
injective scalar extension to a multiple of a form with left adjoint `τ`
has the same left adjoint. -/
theorem leftAdjoint_of_regularFrame {D : Type*} [Ring D] [Algebra ℚ D] (τ : D → D)
    (ψ ψ' : LinearMap.BilinForm ℚ D) (hψ : ∀ b x y : D, ψ (b * x) y = ψ x (τ b * y))
    (R : Type*) [CommRing R] [Algebra ℚ R] (hinj : Function.Injective (algebraMap ℚ R))
    (g : (R ⊗[ℚ] D)ˣ) (c : R)
    (hform : ∀ x y : R ⊗[ℚ] D,
      ψ'.baseChange R (x * (g : R ⊗[ℚ] D)) (y * (g : R ⊗[ℚ] D)) = c * ψ.baseChange R x y)
    (b x y : D) : ψ' (b * x) y = ψ' x (τ b * y) := by
  have hR : ∀ v w : R ⊗[ℚ] D, ψ.baseChange R (((1 : R) ⊗ₜ[ℚ] b) * v) w =
      ψ.baseChange R v (((1 : R) ⊗ₜ[ℚ] τ b) * w) := by
    intro v w
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [mul_add, map_add, LinearMap.add_apply, hv, hv']
    | tmul r x =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => simp only [mul_add, map_add, hw, hw']
      | tmul t y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          LinearMap.BilinForm.baseChange_tmul, hψ]
  have hinv : ∀ v w : R ⊗[ℚ] D, ψ'.baseChange R v w =
      c * ψ.baseChange R (v * ((g⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D))
        (w * ((g⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D)) := by
    intro v w
    rw [← hform, Units.inv_mul_cancel_right, Units.inv_mul_cancel_right]
  have hq : ∀ v w : D, algebraMap ℚ R (ψ' v w) =
      ψ'.baseChange R ((1 : R) ⊗ₜ[ℚ] v) ((1 : R) ⊗ₜ[ℚ] w) := by
    intro v w
    rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.algebraMap_eq_smul_one]
  have e₁ : (1 : R) ⊗ₜ[ℚ] (b * x) = ((1 : R) ⊗ₜ[ℚ] b) * ((1 : R) ⊗ₜ[ℚ] x) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have e₂ : (1 : R) ⊗ₜ[ℚ] (τ b * y) = ((1 : R) ⊗ₜ[ℚ] τ b) * ((1 : R) ⊗ₜ[ℚ] y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  apply hinj
  rw [hq, hq, e₁, e₂, hinv, hinv, mul_assoc ((1 : R) ⊗ₜ[ℚ] b), hR,
    mul_assoc ((1 : R) ⊗ₜ[ℚ] τ b)]

end RegularOperator

section HarrisFrames

open NumberField _root_.Algebra

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option quotPrecheck false in
local notation "σ" => D.rationalInvolution

/-- If right multiplication by `g` carries the twist by `s` of the
scalar-extended reference form to a scalar multiple of the reference form,
then `g s σ(g)` is that scalar. -/
theorem frame_mul_eq_of_form (R : Type) [CommRing R] [Algebra ℚ R]
    (g : (R ⊗[ℚ] A)ˣ) (s : Aˣ) (c : R)
    (hform : ∀ x y : R ⊗[ℚ] A,
      D.harrisHodgePELFormBaseChange C R (x * (g : R ⊗[ℚ] A) * (regularUnitDiagonal R s))
          (y * (g : R ⊗[ℚ] A)) =
        c * D.harrisHodgePELFormBaseChange C R x y) :
    (g : R ⊗[ℚ] A) * (regularUnitDiagonal R s) * ((σ).baseChange R) (g : R ⊗[ℚ] A) =
      algebraMap R (R ⊗[ℚ] A) c := by
  let ψ := D.harrisHodgePELFormBaseChange C R
  let z := (g : R ⊗[ℚ] A) * (regularUnitDiagonal R s) * ((σ).baseChange R) (g : R ⊗[ℚ] A) -
    algebraMap R (R ⊗[ℚ] A) c
  have hz : ∀ y, ψ z y = 0 := by
    intro y
    have h1 := hform 1 y
    rw [one_mul] at h1
    simp only [z, map_sub, LinearMap.sub_apply]
    change ψ ((g : R ⊗[ℚ] A) * (regularUnitDiagonal R s) *
        ((σ).baseChange R) (g : R ⊗[ℚ] A)) y - ψ (algebraMap R (R ⊗[ℚ] A) c) y = 0
    rw [D.harrisHodgePELFormBaseChange_right C R (((σ).baseChange R) (g : R ⊗[ℚ] A)),
      AlgebraInvolution.apply_apply]
    change ψ ((g : R ⊗[ℚ] A) * (regularUnitDiagonal R s)) (y * (g : R ⊗[ℚ] A)) -
      ψ (algebraMap R (R ⊗[ℚ] A) c) y = 0
    rw [h1, Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, LinearMap.smul_apply,
      smul_eq_mul, sub_self]
  exact sub_eq_zero.mp ((D.harrisHodgePELFormBaseChange_nondegenerate C R).1 z hz)

end HarrisFrames

end Langlands.Shimura.PEL
