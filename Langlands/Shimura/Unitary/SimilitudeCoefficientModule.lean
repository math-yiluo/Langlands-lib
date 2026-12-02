import Langlands.Shimura.Coefficients.AlgebraicDifferential
import Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions

/-!
# The coefficient system at infinity of the Harris similitude group

Let `GG` be the similitude group of `σ = D.rationalInvolution` for
`D : CentralSimpleUnitaryData E K A n`, with real Lie algebra `𝔤 = D.realLieAlgebra` and
complexification `𝔤_ℂ = D.complexLieAlgebra` (module
`Langlands.Shimura.Unitary.SimilitudeArchimedean`). For a field `L` with an embedding
`L → ℂ` (an instance `[Algebra L ℂ]`) and an algebraic representation
`ρ : (σ.baseChange L).AlgebraicRepresentation W`, this module equips the complex coefficient
system `ξ = ℂ ⊗_L W` with:

* `D.coefficientRepresentation ρ`, the action of `GG(ℝ)` through `ρ` over `ℂ` along
  `GG(ℝ) → GG(ℂ)` (`ρ.actVia` along `ℝ → ℂ`);
* `D.coefficientLie ρ : 𝔤_ℂ →ₗ⁅ℂ⁆ End_ℂ(ξ)`, the differential of `ρ` over `ℂ`
  (`AlgebraicRepresentation.differential`, characterized by `ρ(1 + εX) = 1 + ε dρ(X)` over the dual
  numbers `ℂ[ε]`, `act_tangentPoint_coefficientLie`), composed with the Lie algebra homomorphism
  `D.complexTowerLie L : 𝔤_ℂ → 𝔤_L(ℂ)` that sends `z ⊗ X` to `z (1 ⊗ X)`;
* their compatibility `coefficientRepresentation_coefficientLie`:
  `k · dρ(x) = dρ(Ad(k) x) · k` for `k ∈ GG(ℝ)` and `x ∈ 𝔤_ℂ`.

See `SimilitudeCoefficientModule.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open AlgebraInvolution

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-! ### The complexified Lie algebra inside `ℂ ⊗_ℚ A` -/

omit [IsScalarTower E K A] in
theorem changeCoefficients_ofReal_smul (r : ℝ) (x : ℝ ⊗[ℚ] A) :
    changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) (r • x) =
      r • changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) x := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [TensorProduct.smul_tmul', changeCoefficients_tmul, changeCoefficients_tmul,
      TensorProduct.smul_tmul']
    congr 1
    simp [Algebra.ofId_apply, Algebra.smul_def]
  | add x y hx hy => rw [smul_add, _root_.map_add, _root_.map_add, hx, hy, smul_add]

/-- The real-linear inclusion `𝔤 → ℂ ⊗_ℚ A`, `X ↦ 1 ⊗ X`. -/
def realLieToComplex : D.realLieAlgebra →ₗ[ℝ] ℂ ⊗[ℚ] A where
  toFun X := changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) (X : ℝ ⊗[ℚ] A)
  map_add' X Y := _root_.map_add _ (X : ℝ ⊗[ℚ] A) Y
  map_smul' r X := changeCoefficients_ofReal_smul r (X : ℝ ⊗[ℚ] A)

omit [IsScalarTower E K A] in
theorem realLieToComplex_mem (X : D.realLieAlgebra) :
    D.realLieToComplex X ∈ (D.rationalInvolution.baseChange ℂ).similitudeLieAlgebra := by
  obtain ⟨c, hc⟩ := X.2
  refine ⟨(c : ℂ), ?_⟩
  change changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) (X : ℝ ⊗[ℚ] A) +
      D.rationalInvolution.baseChange ℂ
        (changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) (X : ℝ ⊗[ℚ] A)) = _
  rw [← changeCoefficients_involution, ← _root_.map_add, hc, changeCoefficients_scalar]
  rfl

/-- The complex-linear map `𝔤_ℂ = ℂ ⊗_ℝ 𝔤 → ℂ ⊗_ℚ A`, `z ⊗ X ↦ z (1 ⊗ X)`. -/
def complexLieLinear : D.complexLieAlgebra →ₗ[ℂ] ℂ ⊗[ℚ] A :=
  LinearMap.liftBaseChange ℂ D.realLieToComplex

omit [IsScalarTower E K A] in
@[simp] theorem complexLieLinear_tmul (z : ℂ) (X : D.realLieAlgebra) :
    D.complexLieLinear (z ⊗ₜ X) = z • D.realLieToComplex X :=
  rfl

omit [IsScalarTower E K A] in
theorem complexLieLinear_mem (x : D.complexLieAlgebra) :
    D.complexLieLinear x ∈ (D.rationalInvolution.baseChange ℂ).similitudeLieAlgebra := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    obtain ⟨c, hc⟩ := D.realLieToComplex_mem X
    refine ⟨z * c, ?_⟩
    rw [complexLieLinear_tmul, (D.rationalInvolution.baseChange ℂ).apply_smul, ← smul_add, hc,
      _root_.map_mul, Algebra.smul_def]
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    rw [_root_.map_add, (D.rationalInvolution.baseChange ℂ).apply_add, _root_.map_add, ← hc, ← hd]
    abel

omit [IsScalarTower E K A] in
theorem complexLieLinear_lie (x y : D.complexLieAlgebra) :
    D.complexLieLinear ⁅x, y⁆ =
      D.complexLieLinear x * D.complexLieLinear y - D.complexLieLinear y * D.complexLieLinear x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    erw [add_lie x₁ x₂ y]
    rw [_root_.map_add, h₁, h₂, _root_.map_add, add_mul, mul_add]
    abel
  | tmul z X =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      erw [lie_add (z ⊗ₜ[ℝ] X) y₁ y₂]
      rw [_root_.map_add, h₁, h₂, _root_.map_add, add_mul, mul_add]
      abel
    | tmul w Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, complexLieLinear_tmul, complexLieLinear_tmul,
        complexLieLinear_tmul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm w z, ← smul_sub]
      congr 1
      change changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
          ((X : ℝ ⊗[ℚ] A) * Y - Y * X) = _
      rw [_root_.map_sub, _root_.map_mul, _root_.map_mul]
      rfl

/-- The Lie algebra homomorphism `𝔤_ℂ → 𝔤(ℂ)` from the complexified Lie algebra of `GG(ℝ)` to the
Lie algebra `{X ∈ ℂ ⊗_ℚ A : X + X* ∈ ℂ · 1}` of the similitude group over `ℂ`. -/
def complexLieHom :
    D.complexLieAlgebra →ₗ⁅ℂ⁆ (D.rationalInvolution.baseChange ℂ).similitudeLieAlgebra where
  toFun x := ⟨D.complexLieLinear x, D.complexLieLinear_mem x⟩
  map_add' x y := Subtype.ext (_root_.map_add D.complexLieLinear x y)
  map_smul' z x := Subtype.ext (map_smul D.complexLieLinear z x)
  map_lie' {x y} := Subtype.ext (D.complexLieLinear_lie x y)

omit [IsScalarTower E K A] in
@[simp] theorem complexLieHom_coe (x : D.complexLieAlgebra) :
    ((D.complexLieHom x : (D.rationalInvolution.baseChange ℂ).similitudeLieAlgebra) :
      ℂ ⊗[ℚ] A) = D.complexLieLinear x :=
  rfl

omit [IsScalarTower E K A] in
theorem realLieToComplex_realAdjoint (k : D.rationalInvolution.Points ℝ) (X : D.realLieAlgebra) :
    D.realLieToComplex (D.realAdjoint k X) =
      changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) (k.1.1 : ℝ ⊗[ℚ] A) *
        D.realLieToComplex X *
        changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
          ((k.1.1⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) := by
  change changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
      ((k.1.1 : ℝ ⊗[ℚ] A) * (X : ℝ ⊗[ℚ] A) * ((k.1.1⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A)) = _
  rw [_root_.map_mul, _root_.map_mul]
  rfl

omit [IsScalarTower E K A] in
/-- `𝔤_ℂ → 𝔤(ℂ)` intertwines `Ad(k) ⊗ 1` and `Ad(k)` for `k ∈ GG(ℝ) ⊆ GG(ℂ)`. -/
theorem complexLieHom_complexAdjoint (k : D.rationalInvolution.Points ℝ)
    (x : D.complexLieAlgebra) :
    D.complexLieHom (D.complexAdjoint k x) =
      D.rationalInvolution.pointsAdjoint ℂ
        (D.rationalInvolution.pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) k)
        (D.complexLieHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    apply Subtype.ext
    rw [complexAdjoint_tmul, complexLieHom_coe, complexLieLinear_tmul, pointsAdjoint_coe,
      complexLieHom_coe, complexLieLinear_tmul, realLieToComplex_realAdjoint, mul_smul_comm,
      smul_mul_assoc]
    rfl
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

/-! ### The coefficient system `ξ = ℂ ⊗_{L} W` -/

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
variable {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

omit [NumberField E] [IsScalarTower E K A] [IsScalarTower ℚ E A] in
include D in
variable (L) in
/-- `ℂ → ℂ ⊗_L (L ⊗_ℚ A)` is injective. -/
theorem injective_algebraMap_complex :
    Function.Injective (algebraMap ℂ (ℂ ⊗[L] (L ⊗[ℚ] A))) := by
  have : IsSimpleRing A := D.simple
  have hA : Function.Injective (algebraMap ℚ A) := (algebraMap ℚ A).injective
  have hL : Function.Injective (algebraMap L (L ⊗[ℚ] A)) :=
    Algebra.TensorProduct.includeLeft_injective (S := L) hA
  exact Algebra.TensorProduct.includeLeft_injective (S := ℂ) hL

/-- **The action of `GG(ℝ)` on the coefficient system** `ξ = ℂ ⊗_L W`: through `ρ` over `ℂ`
along `GG(ℝ) → GG(ℂ)` (`ρ.actVia` along `ℝ → ℂ`). -/
def coefficientRepresentation :
    Representation ℂ (D.rationalInvolution.Points ℝ) (ℂ ⊗[L] W) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (ρ.actVia ((Algebra.ofId ℝ ℂ).restrictScalars ℚ))

omit [IsScalarTower E K A] in
theorem coefficientRepresentation_apply (k : D.rationalInvolution.Points ℝ) (y : ℂ ⊗[L] W) :
    D.coefficientRepresentation ρ k y =
      ρ.act ℂ (D.rationalInvolution.towerPoints L ℂ
        (D.rationalInvolution.pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) k)) y :=
  rfl

variable (L) in
/-- The Lie algebra homomorphism `𝔤_ℂ → 𝔤(ℂ) → 𝔤_L(ℂ)` into the Lie algebra of the similitude
group of `σ ⊗ L` over `ℂ`, through `towerLie`. -/
def complexTowerLie :
    D.complexLieAlgebra →ₗ⁅ℂ⁆
      ((D.rationalInvolution.baseChange L).baseChange ℂ).similitudeLieAlgebra :=
  (towerLie D.rationalInvolution L ℂ).comp D.complexLieHom

/-- **The action of `𝔤_ℂ` on the coefficient system** `ξ = ℂ ⊗_L W`: the differential
`dρ` of `ρ` over `ℂ` (`AlgebraicRepresentation.differential`, defined by
`ρ(1 + εX) = 1 + ε dρ(X)` over the dual numbers `ℂ[ε]`), composed with the Lie algebra
homomorphism `𝔤_ℂ → 𝔤_L(ℂ)` (`complexTowerLie`). -/
def coefficientLie : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[L] W) :=
  (ρ.differential ℂ (D.injective_algebraMap_complex L)).comp (D.complexTowerLie L)

omit [IsScalarTower E K A] in
theorem coefficientLie_apply (x : D.complexLieAlgebra) :
    D.coefficientLie ρ x = ρ.differential ℂ (D.injective_algebraMap_complex L)
      (D.complexTowerLie L x) :=
  rfl

omit [IsScalarTower E K A] in
/-- **Compatibility of the two actions** on `ξ`: `k · dρ(x) = dρ(Ad(k) x) · k` for
`k ∈ GG(ℝ)` and `x ∈ 𝔤_ℂ`. -/
theorem coefficientRepresentation_coefficientLie (k : D.rationalInvolution.Points ℝ)
    (x : D.complexLieAlgebra) :
    D.coefficientRepresentation ρ k * D.coefficientLie ρ x =
      D.coefficientLie ρ (D.complexAdjoint k x) * D.coefficientRepresentation ρ k := by
  apply LinearMap.ext
  intro y
  have hx : D.complexTowerLie L (D.complexAdjoint k x) =
      (D.rationalInvolution.baseChange L).pointsAdjoint ℂ
        (D.rationalInvolution.towerPoints L ℂ
          (D.rationalInvolution.pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) k))
        (D.complexTowerLie L x) := by
    rw [complexTowerLie, LieHom.comp_apply, LieHom.comp_apply, complexLieHom_complexAdjoint,
      towerLie_pointsAdjoint]
  rw [Module.End.mul_apply, Module.End.mul_apply, coefficientLie_apply, coefficientLie_apply, hx,
    coefficientRepresentation_apply, coefficientRepresentation_apply]
  exact (ρ.differential_pointsAdjoint _ _ _ y).symm

omit [IsScalarTower E K A] in
/-- The defining property of the action of `𝔤_ℂ` on `ξ`: over the dual numbers `ℂ[ε]`,
`ρ(1 + εX) y = y + ε dρ(x) y`, where `X ∈ 𝔤_L(ℂ)` is the image of `x ∈ 𝔤_ℂ`. -/
theorem act_tangentPoint_coefficientLie (x : D.complexLieAlgebra) (y : ℂ ⊗[L] W) :
    ρ.act (DualRing ℂ) ((D.rationalInvolution.baseChange L).tangentPoint
        (D.complexTowerLie L x : ℂ ⊗[L] (L ⊗[ℚ] A))
        (((D.rationalInvolution.baseChange L).baseChange ℂ).lieMultiplier
          (D.injective_algebraMap_complex L) (D.complexTowerLie L x))
        (((D.rationalInvolution.baseChange L).baseChange ℂ).add_apply_eq_lieMultiplier
          (D.injective_algebraMap_complex L) (D.complexTowerLie L x)))
        (dualIncl W y) =
      dualIncl W y + dualEps W (D.coefficientLie ρ x y) :=
  ρ.act_tangentPoint_differential _ _ y

end CentralSimpleUnitaryData

end Langlands.Shimura
