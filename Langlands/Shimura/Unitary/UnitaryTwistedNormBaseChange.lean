import Langlands.Algebra.BaseChangeElementCentralizer
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower
import Langlands.Shimura.Unitary.UnitaryTwistedNorm

/-! # Scalar extension of the twisted norm centralizer -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple Langlands.TraceFormula
open scoped TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  (R : Type*) [CommRing R] [Algebra k R]

/-- Scalar extension of units along the inclusion of the algebra in its tensor product. -/
def baseChangeUnit : Aˣ →* (R ⊗[k] A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A).toMonoidHom

@[simp] theorem baseChangeUnit_val (x : Aˣ) :
    (baseChangeUnit R x).val = (1 : R) ⊗ₜ[k] x.val := rfl

variable (σ : AlgebraInvolution k A) (δ : Aˣ)

set_option hygiene false in
local notation "s" => σ.baseChange R
set_option hygiene false in
local notation "δR" => baseChangeUnit R δ
set_option hygiene false in
local notation "C" => σ.normCentralizer δ
set_option hygiene false in
local notation "CR" => (s).normCentralizer δR

/-- The twisted norm commutes with scalar extension of the original units. -/
theorem twistedNorm_baseChange :
    (s).twistedNorm δR = baseChangeUnit R (σ.twistedNorm δ) := by
  have hθ : (s).inverseUnits δR = baseChangeUnit R (σ.inverseUnits δ) := by
    apply Units.ext
    rfl
  rw [twistedNorm, hθ, ← _root_.map_mul]
  rfl

@[simp] theorem twistLinear_baseChange_tmul (r : R) (x : A) :
    (s).twistLinear δR (r ⊗ₜ[k] x) = r ⊗ₜ[k] (σ.twistLinear δ x) := by
  change ((1 : R) ⊗ₜ[k] δ.val) * (r ⊗ₜ[k] σ x) * ((1 : R) ⊗ₜ[k] (δ⁻¹ : Aˣ).val) =
    r ⊗ₜ[k] (δ.val * σ x * (δ⁻¹ : Aˣ).val)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

variable [Module.Flat k R]

omit [Module.Flat k R] in
private theorem baseChange_normCentralizer_eq :
    Subalgebra.centralizer R {((1 : R) ⊗ₜ[k] (σ.twistedNorm δ).val)} = CR := by
  change _ = Subalgebra.centralizer R {((s).twistedNorm δR).val}
  rw [twistedNorm_baseChange, baseChangeUnit_val]

/-- Under flat extension of scalars the ordinary centralizer of the norm becomes
the ordinary centralizer of the extended norm. -/
def normCentralizerBaseChangeEquiv : R ⊗[k] C ≃ₐ[R] CR :=
  (baseChangeElementCentralizer R (σ.twistedNorm δ).val).trans
    (Subalgebra.equivOfEq _ _ (baseChange_normCentralizer_eq R σ δ))

@[simp] theorem normCentralizerBaseChangeEquiv_val (x : R ⊗[k] C) :
    (normCentralizerBaseChangeEquiv R σ δ x).val =
      Algebra.TensorProduct.map (AlgHom.id R R) (C).val x := rfl

/-- The centralizer isomorphism under scalar extension respects the two
twisted involutions. -/
theorem normCentralizerBaseChangeEquiv_involution (x : R ⊗[k] C) :
    normCentralizerBaseChangeEquiv R σ δ ((σ.normCentralizerInvolution δ).baseChange R x) =
      (s).normCentralizerInvolution δR (normCentralizerBaseChangeEquiv R σ δ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    apply Subtype.ext
    change (normCentralizerBaseChangeEquiv R σ δ
      ((σ.normCentralizerInvolution δ).baseChange R (r ⊗ₜ[k] y))).val =
      (s).twistLinear δR (normCentralizerBaseChangeEquiv R σ δ (r ⊗ₜ[k] y)).val
    simp only [baseChange_tmul, normCentralizerBaseChangeEquiv_val, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, twistLinear_baseChange_tmul]
    rfl

/-- The twisted centralizer over a flat test algebra is the unitary group of the
scalar extension of the norm centralizer with its restricted involution. -/
def twistedCentralizerBaseChangeEquiv :
    twistedCentralizer (s).inverseUnits δR ≃* ((σ.normCentralizerInvolution δ).baseChange R).unitary :=
  ((s).twistedCentralizerUnitaryEquiv δR).trans
    (unitaryEquiv ((σ.normCentralizerInvolution δ).baseChange R)
      ((s).normCentralizerInvolution δR) (normCentralizerBaseChangeEquiv R σ δ)
      (normCentralizerBaseChangeEquiv_involution R σ δ)).symm

end Langlands.Shimura.AlgebraInvolution
