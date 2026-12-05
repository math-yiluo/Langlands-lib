import Langlands.AbelianScheme.ComplexRationalFullFaithfulness
import Langlands.AbelianScheme.ComplexRationalPeriod

/-! # The real realization of rational periods of complex abelian schemes -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.ComplexExponential

open TensorProduct.AlgebraTensorModule

variable {X : AbelianScheme ComplexBase} (u : ComplexExponential X)

local notation "Λ" => u.periodLattice
local notation "H" => (ℚ ⊗[ℤ] Λ)
local notation "V" => (Fin u.dimension → ℂ)

private def integralRealPeriodEquiv : (ℝ ⊗[ℤ] Λ) ≃ₗ[ℝ] V := by
  let b := Module.finBasis ℤ Λ
  exact ((b.baseChange ℝ).equivFun).trans (b.ofZLatticeBasis ℝ Λ).equivFun.symm

private theorem integralRealPeriodEquiv_tmul (r : ℝ) (x : Λ) :
    u.integralRealPeriodEquiv (r ⊗ₜ[ℤ] x) = r • (x : V) := by
  let b := Module.finBasis ℤ Λ
  have he : u.integralRealPeriodEquiv.toLinearMap = (Λ).subtype.liftBaseChange ℝ := by
    apply (b.baseChange ℝ).ext
    intro j
    change (b.ofZLatticeBasis ℝ Λ).equivFun.symm ((b.baseChange ℝ).equivFun (b.baseChange ℝ j)) =
      ((Λ).subtype.liftBaseChange ℝ) (b.baseChange ℝ j)
    have hb : (b.baseChange ℝ).equivFun (b.baseChange ℝ j) =
        (b.ofZLatticeBasis ℝ Λ).equivFun (b.ofZLatticeBasis ℝ Λ j) := by
      funext i
      simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self]
    rw [hb, LinearEquiv.symm_apply_apply,
      Module.Basis.ofZLatticeBasis_apply, Module.Basis.baseChange_apply,
      LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  exact LinearMap.congr_fun he _

/-- The real scalar extension of rational periods is the normalized Lie space. -/
def realPeriodEquiv : (ℝ ⊗[ℚ] H) ≃ₗ[ℝ] V :=
  (cancelBaseChange ℤ ℚ ℝ ℝ Λ).trans u.integralRealPeriodEquiv

@[simp] theorem realPeriodEquiv_tmul_tmul (r : ℝ) (q : ℚ) (x : Λ) :
    u.realPeriodEquiv (r ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] x)) = ((q : ℝ) * r) • (x : V) := by
  rw [realPeriodEquiv, LinearEquiv.trans_apply, cancelBaseChange_tmul, integralRealPeriodEquiv_tmul]
  rfl

/-- The rational bilinear form associated to an integral Riemann form. -/
def rationalRiemannForm (B : ComplexRiemannForm Λ) : LinearMap.BilinForm ℚ H :=
  B.integralForm.baseChange ℚ

/-- Realizing rational homology identifies the scalar extension of the
integral Riemann form with the given form on the actual Lie coordinates. -/
theorem realPeriodEquiv_rationalRiemannForm (B : ComplexRiemannForm Λ)
    (x y : ℝ ⊗[ℚ] H) :
    B.realForm (u.realPeriodEquiv x) (u.realPeriodEquiv y) =
      (u.rationalRiemannForm B).baseChange ℝ x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul s y =>
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hx']
      | tmul q x =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
        | tmul t y =>
          simp only [realPeriodEquiv_tmul_tmul, LinearMap.map_smul₂, map_smul, LinearMap.smul_apply,
            smul_eq_mul, B.integral_agreement, rationalRiemannForm,
            LinearMap.BilinForm.baseChange_tmul, zsmul_eq_mul, Rat.smul_def]
          push_cast
          ring

end Langlands.AbelianScheme.ComplexExponential

namespace Langlands.AbelianScheme.ComplexExponentialSystem

variable (u : ComplexExponentialSystem) {X Y : AbelianScheme ComplexBase}

@[simp] theorem realPeriodEquiv_tmul (r : ℝ) (v : ℚ ⊗[ℤ] (u.obj X).periodLattice) :
    (u.obj X).realPeriodEquiv (r ⊗ₜ[ℚ] v) = r • u.rationalPeriodInclusion X v := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, smul_add, hv, hw]
  | tmul q v =>
    rw [ComplexExponential.realPeriodEquiv_tmul_tmul, rationalPeriodInclusion_tmul, ← Rat.cast_smul_eq_qsmul ℝ,
      smul_smul, mul_comm]

/-- Rational homomorphisms act compatibly on the real period inclusion and
on the normalized complex Lie spaces. -/
theorem rationalCoordinateDifferential_period (f : Hom0 X Y)
    (v : ℚ ⊗[ℤ] (u.obj X).periodLattice) :
    u.rationalCoordinateDifferential f (u.rationalPeriodInclusion X v) =
      u.rationalPeriodInclusion Y (u.rationalPeriodMap f v) := by
  induction f using TensorProduct.inductionOn with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | tmul q f =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul r v =>
      simp only [rationalCoordinateDifferential_tmul, rationalPeriodMap_tmul,
        rationalPeriodInclusion_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul, map_smul,
        LinearMapClass.map_smul_of_tower]
      rw [map_rat_smul]
      rfl

/-- The real period equivalence transports the original rational period
map to the real restriction of the original complex differential. -/
theorem realPeriodEquiv_naturality (f : Hom0 X Y)
    (v : ℝ ⊗[ℚ] (ℚ ⊗[ℤ] (u.obj X).periodLattice)) :
    (u.obj Y).realPeriodEquiv ((u.rationalPeriodMap f).baseChange ℝ v) =
      u.rationalCoordinateDifferential f ((u.obj X).realPeriodEquiv v) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul r v =>
    simp only [LinearMap.baseChange_tmul, realPeriodEquiv_tmul]
    rw [LinearMap.map_smul_of_tower, rationalCoordinateDifferential_period]

end Langlands.AbelianScheme.ComplexExponentialSystem
