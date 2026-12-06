import Langlands.Representation.Archimedean.MatrixAdjointCenter
import Langlands.Shimura.Unitary.ComplexScalarInvolution
import Langlands.Shimura.Unitary.RationalScalarExtension
import Langlands.Shimura.Unitary.SimilitudeCoefficientModule
import Langlands.Shimura.Unitary.SimilitudePairChart
import Mathlib.RepresentationTheory.Irreducible

/-! # The central action on the Harris algebraic coefficients -/

noncomputable section

open Algebra NumberField Langlands.Archimedean Langlands.Shimura.AlgebraInvolution
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (L : Type) [Field L] [Algebra ℚ L] [Algebra L ℂ]

local notation "I" => E →+* ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "H" => HarrisLieAlgebra n I
local notation "B" => ℂ ⊗[L] (L ⊗[ℚ] A)
local notation "σ" => D.rationalInvolution
local notation "τ" => ((σ).baseChange L).baseChange ℂ
local notation "ν" => (τ).lieMultiplier (D.injective_algebraMap_complex L)
local notation "𝔤L" => (τ).similitudeLieAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ

private def coefficientMatrixEquiv : B ≃ₐ[ℂ] (I → M × M) :=
  (baseChangeTowerEquiv ℚ L ℂ A).symm.trans (C.scalarMatrixEquiv D.totallyRealBasis ℂ)

private theorem coefficientMatrixEquiv_involution (x : B) :
    coefficientMatrixEquiv D C L (τ x) =
      harrisScalarMatrixInvolution ℂ n I C.distinguished (coefficientMatrixEquiv D C L x) := by
  let e := baseChangeTowerEquiv ℚ L ℂ A
  have h : e.symm (τ x) = (σ).baseChange ℂ (e.symm x) := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rw [baseChangeTowerEquiv_involution L ℂ σ]
    exact congrArg τ (e.apply_symm_apply x).symm
  change C.scalarMatrixEquiv D.totallyRealBasis ℂ (e.symm (τ x)) = _
  rw [h, C.scalarMatrixEquiv_involution ℂ D.totallyRealBasis]
  rfl

private def coefficientMatrices : B →ₐ[ℂ] (I → M) :=
  AlgHom.pi fun j =>
    (AlgHom.fst ℂ M M).comp
      ((Pi.evalAlgHom ℂ (fun _ : I => M × M) j).comp (coefficientMatrixEquiv D C L).toAlgHom)

private def coefficientCoordinates : 𝔤L →ₗ⁅ℂ⁆ H where
  toFun x := HarrisLieAlgebra.mk (ν x) (coefficientMatrices D C L x.val)
  map_add' x y :=
    HarrisLieAlgebra.ext (_root_.map_add ν x y)
      (_root_.map_add (coefficientMatrices D C L) x.val y.val)
  map_smul' c x :=
    HarrisLieAlgebra.ext (_root_.map_smul ν c x) (_root_.map_smul (coefficientMatrices D C L) c x.val)
  map_lie' {x y} := by
    apply HarrisLieAlgebra.ext
    · change ν ⁅x, y⁆ = ν x * ν y - ν y * ν x
      rw [(τ).lieMultiplier_lie, mul_comm (ν x) (ν y), sub_self]
    · change coefficientMatrices D C L (x.val * y.val - y.val * x.val) =
        coefficientMatrices D C L x.val * coefficientMatrices D C L y.val -
          coefficientMatrices D C L y.val * coefficientMatrices D C L x.val
      rw [_root_.map_sub, _root_.map_mul, _root_.map_mul]

private theorem coefficientCoordinates_second (x : 𝔤L) (j : I) :
    (coefficientMatrixEquiv D C L x.val j).2 =
      algebraMap ℂ M (coefficientCoordinates D C L x).factor -
        ComplexMatrix.signatureTransposeOver ℂ n (if j = C.distinguished then n - 1 else n)
          ((coefficientCoordinates D C L x).matrices j) := by
  have h := congrArg (fun y : B => (coefficientMatrixEquiv D C L y j).2)
    ((τ).add_apply_eq_lieMultiplier (D.injective_algebraMap_complex L) x)
  simp only [_root_.map_add, coefficientMatrixEquiv_involution, AlgEquiv.commutes] at h
  change (coefficientMatrixEquiv D C L x.val j).2 +
    (ComplexMatrix.scalarSignatureInvolution ℂ n (if j = C.distinguished then n - 1 else n)
      (coefficientMatrixEquiv D C L x.val j)).2 = algebraMap ℂ M (ν x) at h
  rw [ComplexMatrix.scalarSignatureInvolution_apply] at h
  exact eq_sub_of_add_eq h

private theorem coefficientCoordinates_injective : Function.Injective (coefficientCoordinates D C L) := by
  intro x y h
  apply Subtype.ext
  apply (coefficientMatrixEquiv D C L).injective
  funext j
  apply Prod.ext
  · exact congrArg (fun z : H => z.matrices j) h
  · rw [coefficientCoordinates_second, coefficientCoordinates_second, h]

private theorem realToComplex_tower (x : ℝ ⊗[ℚ] A) :
    baseChangeTowerEquiv ℚ ℝ ℂ A
      (changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) x) =
      (1 : ℂ) ⊗ₜ[ℝ] x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [changeCoefficients_tmul, baseChangeTowerEquiv_tmul]
    have h := TensorProduct.smul_tmul (R := ℝ) r (1 : ℂ) ((1 : ℝ) ⊗ₜ[ℚ] a)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.smul_def r (1 : ℂ), mul_one] at h
    exact h
  | add x y hx hy =>
    simp only [_root_.map_add, TensorProduct.tmul_add, hx, hy]

private theorem coefficientCoordinates_complexTowerLie (x : D.complexLieAlgebra) :
    coefficientCoordinates D C L (D.complexTowerLie L x) = D.complexLieChartEquiv C x := by
  have hone (X : D.realLieAlgebra) :
      coefficientCoordinates D C L (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] X)) =
        D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    let f := changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
    let t := towerMap (A := A) L ℂ
    have hX : (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] X)).val = t (f X.val) := by
      simp only [complexTowerLie, LieHom.comp_apply, towerLie_coe, complexLieHom_coe,
        complexLieLinear_tmul, one_smul]
      rfl
    rw [D.complexLieChartEquiv_tmul, one_smul]
    apply HarrisLieAlgebra.ext
    · change ν (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] X)) =
        (((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real X : ℂ)
      apply (τ).lieMultiplier_eq
      rw [hX]
      change t (f X.val) + τ (t (f X.val)) = _
      rw [← towerMap_involution, ← _root_.map_add, ← changeCoefficients_involution, ← _root_.map_add,
        ((σ).baseChange ℝ).add_apply_eq_lieMultiplier D.injective_algebraMap_real X,
        changeCoefficients_scalar, towerMap_scalar]
      rfl
    · funext j
      change (coefficientMatrixEquiv D C L (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] X)).val j).1 =
        D.realMatrixEquiv C X.val j
      rw [hX]
      have ht : (baseChangeTowerEquiv ℚ L ℂ A).symm (t (f X.val)) = f X.val := by
        change (baseChangeTowerEquiv ℚ L ℂ A).symm (towerMap L ℂ (f X.val)) = f X.val
        rw [← baseChangeTowerEquiv_toAlgHom_eq_towerMap]
        exact (baseChangeTowerEquiv ℚ L ℂ A).symm_apply_apply _
      change (C.iteratedScalarMatrixEquiv D.totallyRealBasis ℂ
        (baseChangeTowerEquiv ℚ ℝ ℂ A
          ((baseChangeTowerEquiv ℚ L ℂ A).symm (t (f X.val)))) j).1 = _
      rw [ht, realToComplex_tower, C.iteratedScalarMatrixEquiv_tmul]
      simp [realMatrixEquiv, Algebra.algebraMap_self]
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, _root_.map_smul, _root_.map_smul, _root_.map_smul, hone]
  | add x y hx hy =>
    simp only [_root_.map_add, hx, hy]

private def coefficientChart : 𝔤L ≃ₗ⁅ℂ⁆ H :=
  LieEquiv.ofBijective (coefficientCoordinates D C L)
    ⟨coefficientCoordinates_injective D C L, fun x => by
      obtain ⟨y, rfl⟩ := (D.complexLieChartEquiv C).surjective x
      exact ⟨D.complexTowerLie L y, coefficientCoordinates_complexTowerLie D C L y⟩⟩

private def coefficientTowerEquiv : D.complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝔤L :=
  (D.complexLieChartEquiv C).trans (coefficientChart D C L).symm

private theorem coefficientTowerEquiv_toLieHom :
    (coefficientTowerEquiv D C L).toLieHom = D.complexTowerLie L := by
  apply LieHom.ext
  intro x
  apply (coefficientChart D C L).injective
  change coefficientChart D C L ((coefficientChart D C L).symm (D.complexLieChartEquiv C x)) =
    coefficientCoordinates D C L (D.complexTowerLie L x)
  rw [LieEquiv.apply_symm_apply, coefficientCoordinates_complexTowerLie]

private def coefficientAdjoint (g : ((σ).baseChange L).Points ℂ) : 𝔤L →ₗ⁅ℂ⁆ 𝔤L where
  toLinearMap := ((σ).baseChange L).pointsAdjoint ℂ g
  map_lie' := (τ).similitudeAdjoint_lie g _ _

private def coefficientUnit (g : ((σ).baseChange L).Points ℂ) : Hˣ :=
  Units.map ((MonoidHom.inr ℂ (I → M)).comp (coefficientMatrices D C L).toMonoidHom) g.val.1

private theorem coefficientChart_adjoint (g : ((σ).baseChange L).Points ℂ) (x : 𝔤L) :
    coefficientChart D C L (coefficientAdjoint D L g x) =
      ComplexGenericLarge.conjLieB (coefficientUnit D C L g) (coefficientChart D C L x) := by
  rw [ComplexGenericLarge.conjLieB_apply]
  apply HarrisLieAlgebra.ext
  · change ν (coefficientAdjoint D L g x) = 1 * ν x * 1
    rw [one_mul, mul_one]
    apply (τ).lieMultiplier_eq
    change (g.val.1 : B) * x.val * (g.val.1⁻¹ : Bˣ) +
      τ ((g.val.1 : B) * x.val * (g.val.1⁻¹ : Bˣ)) = _
    rw [apply_conj_of_mem_similitudes (show (τ).similitudes from g), ← add_mul, ← mul_add,
      (τ).add_apply_eq_lieMultiplier (D.injective_algebraMap_complex L) x, ← Algebra.commutes,
      mul_assoc, Units.mul_inv, mul_one]
  · let f := coefficientMatrices D C L
    change f ((g.val.1 : B) * x.val * (g.val.1⁻¹ : Bˣ)) =
      f (g.val.1 : B) * f x.val * f (g.val.1⁻¹ : Bˣ)
    rw [_root_.map_mul, _root_.map_mul]

variable {L}
variable {W : Type a} [AddCommGroup W] [Module L W]
variable (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "ξ" => (ℂ ⊗[L] W)

local notation "r" =>
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ) :
    Representation ℂ (((σ).baseChange L).Points ℂ) ξ)
local notation "dρ" => (ρ.differential ℂ (D.injective_algebraMap_complex L) :
  𝔤L →ₗ⁅ℂ⁆ Module.End ℂ ξ)

omit [IsScalarTower E F A] in
private theorem differential_enveloping_covariant (g : ((σ).baseChange L).Points ℂ) (u : U 𝔤L) :
    UniversalEnvelopingAlgebra.lift ℂ dρ (InfinitesimalCharacter.envMap (coefficientAdjoint D L g) u) *
      (r g : Module.End ℂ ξ) = (r g : Module.End ℂ ξ) * UniversalEnvelopingAlgebra.lift ℂ dρ u := by
  induction u using InfinitesimalCharacter.envInduction with
  | algebraMap c =>
    simp only [AlgHom.commutes]
    exact Algebra.commutes c (r g)
  | ι x =>
    rw [InfinitesimalCharacter.envMap_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    apply LinearMap.ext
    exact ρ.differential_pointsAdjoint (D.injective_algebraMap_complex L) g x
  | mul x y hx hy =>
    simp only [_root_.map_mul]
    rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | add x y hx hy =>
    simp only [_root_.map_add, add_mul, mul_add, hx, hy]

include C in
private theorem differential_central_scalar [FiniteDimensional L W]
    (hirr : Representation.IsIrreducible r) {z : U 𝔤L} (hz : z ∈ Z _) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ dρ z = c • (1 : Module.End ℂ ξ) := by
  have : Representation.IsIrreducible r := hirr
  let f : Representation.IntertwiningMap r r :=
    { toLinearMap := UniversalEnvelopingAlgebra.lift ℂ dρ z
      isIntertwining' := fun g => by
        have hfix := envMap_fixes_center_of_matrixChart (coefficientChart D C L)
          (coefficientAdjoint D L g) (coefficientUnit D C L g) (coefficientChart_adjoint D C L g) hz
        have h := differential_enveloping_covariant D ρ g z
        rw [hfix] at h
        exact h }
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective f
  exact ⟨c, (congrArg Representation.IntertwiningMap.toLinearMap hc).symm⟩

include C in
/-- Every central element acts by a scalar on the complexified algebraic coefficients of an
irreducible Harris coefficient representation. -/
theorem coefficientLie_central_scalar [FiniteDimensional L W] (hirr : Representation.IsIrreducible r)
    {z : U D.complexLieAlgebra} (hz : z ∈ Z _) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ (D.coefficientLie ρ) z = c • (1 : Module.End ℂ ξ) := by
  let e := Langlands.Algebra.LieEnvelopingEquiv.enveloping (coefficientTowerEquiv D C L)
  obtain ⟨c, hc⟩ := differential_central_scalar D C ρ
    (z := e z) hirr (Langlands.Algebra.LieEnvelopingEquiv.center e ⟨z, hz⟩).property
  refine ⟨c, ?_⟩
  have h : (UniversalEnvelopingAlgebra.lift ℂ dρ).comp e.toAlgHom =
      UniversalEnvelopingAlgebra.lift ℂ (D.coefficientLie ρ) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change UniversalEnvelopingAlgebra.lift ℂ dρ (e (UniversalEnvelopingAlgebra.ι ℂ x)) =
      UniversalEnvelopingAlgebra.lift ℂ (D.coefficientLie ρ) (UniversalEnvelopingAlgebra.ι ℂ x)
    rw [Langlands.Algebra.LieEnvelopingEquiv.enveloping_generator,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
      D.coefficientLie_apply]
    exact congrArg dρ (DFunLike.congr_fun (coefficientTowerEquiv_toLieHom D C L) x)
  exact (AlgHom.congr_fun h z).symm.trans hc

end Langlands.Shimura.CentralSimpleUnitaryData
