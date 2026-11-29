import Langlands.Algebra.ComplexLieExtension
import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Algebra.SignedCartanCasimir
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Formal adjoints of complex enveloping operators -/

noncomputable section

open scoped TensorProduct
open MulOpposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Algebra

open SignedCartanCasimir

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)

private abbrev oppositeConjugateAlgebra (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    Algebra ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L))ᵐᵒᵖ :=
  Algebra.compHom _ (starRingEnd ℂ)

private def formalAdjointHom :
    let := oppositeConjugateAlgebra L
    { f : U →ₐ[ℂ] Uᵐᵒᵖ // ∀ X : L, f (realGenerator X) = op (-(realGenerator X : U)) } := by
  letI realAlgebra : Algebra ℝ Uᵐᵒᵖ := Algebra.restrictScalars ℝ ℂ _
  letI complexAlgebra : Algebra ℂ Uᵐᵒᵖ := oppositeConjugateAlgebra L
  letI : SMul ℝ Uᵐᵒᵖ := realAlgebra.toSMul
  letI : SMul ℂ Uᵐᵒᵖ := complexAlgebra.toSMul
  letI : IsScalarTower ℝ ℂ Uᵐᵒᵖ := IsScalarTower.of_algebraMap_eq (R := ℝ) (S := ℂ) (A := Uᵐᵒᵖ) fun r => by
    change op (algebraMap ℂ U (r : ℂ)) = op (algebraMap ℂ U (star (r : ℂ)))
    rw [Complex.star_def, Complex.conj_ofReal]
  let rho : L →ₗ⁅ℝ⁆ Uᵐᵒᵖ := {
    (opLinearEquiv ℝ).toLinearMap.comp (-realGenerator.toLinearMap) with
    map_lie' := by
      intro X Y
      change op (-(realGenerator ⁅X, Y⁆ : U)) = op (-realGenerator Y * -realGenerator X -
        -realGenerator X * -realGenerator Y)
      rw [LieHom.map_lie, Ring.lie_def, neg_sub, neg_mul_neg, neg_mul_neg] }
  refine ⟨ComplexLieExtension.enveloping rho, fun X => ?_⟩
  rw [realGenerator_apply, ComplexLieExtension.enveloping_real_generator]
  rfl

/-- The conjugate-linear formal adjoint in the complex enveloping algebra, which negates
real Lie generators and reverses the order of multiplication. -/
def envelopingFormalAdjoint (x : U) : U :=
  unop (formalAdjointHom.val x)

@[simp] theorem envelopingFormalAdjoint_zero : envelopingFormalAdjoint (0 : U) = 0 := by
  simp only [envelopingFormalAdjoint, map_zero, unop_zero]

@[simp] theorem envelopingFormalAdjoint_add (x y : U) :
    envelopingFormalAdjoint (x + y) = envelopingFormalAdjoint x + envelopingFormalAdjoint y := by
  simp only [envelopingFormalAdjoint, map_add, unop_add]

@[simp] theorem envelopingFormalAdjoint_mul (x y : U) :
    envelopingFormalAdjoint (x * y) = envelopingFormalAdjoint y * envelopingFormalAdjoint x := by
  simp only [envelopingFormalAdjoint, map_mul, unop_mul]

@[simp] theorem envelopingFormalAdjoint_algebraMap (z : ℂ) :
    envelopingFormalAdjoint (algebraMap ℂ U z) = algebraMap ℂ U (star z) := by
  let := oppositeConjugateAlgebra L
  exact congrArg unop (formalAdjointHom.val.commutes z)

@[simp] theorem envelopingFormalAdjoint_smul (z : ℂ) (x : U) :
    envelopingFormalAdjoint (z • x) = star z • envelopingFormalAdjoint x := by
  rw [Algebra.smul_def, envelopingFormalAdjoint_mul, envelopingFormalAdjoint_algebraMap,
    ← Algebra.commutes (star z) (envelopingFormalAdjoint x), ← Algebra.smul_def]

@[simp] theorem envelopingFormalAdjoint_one : envelopingFormalAdjoint (1 : U) = 1 := by
  simp only [envelopingFormalAdjoint, map_one, unop_one]

@[simp] theorem envelopingFormalAdjoint_neg (x : U) :
    envelopingFormalAdjoint (-x) = -envelopingFormalAdjoint x := by
  simp only [envelopingFormalAdjoint, map_neg, unop_neg]

@[simp] theorem envelopingFormalAdjoint_realGenerator (X : L) :
    envelopingFormalAdjoint (realGenerator X) = -(realGenerator X : U) :=
  congrArg unop (formalAdjointHom.property X)

@[simp] theorem envelopingFormalAdjoint_involutive (x : U) :
    envelopingFormalAdjoint (envelopingFormalAdjoint x) = x := by
  let adj := envelopingFormalAdjoint (L := L)
  let twice : U →ₐ[ℂ] U := {
    toFun := adj ∘ adj
    map_one' := by simp [adj, Function.comp_apply]
    map_mul' a b := by simp [adj, Function.comp_apply]
    map_zero' := by simp [adj, Function.comp_apply]
    map_add' a b := by simp [adj, Function.comp_apply]
    commutes' z := by simp [adj, Function.comp_apply] }
  have h : twice = AlgHom.id ℂ U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro Z
    change adj (adj (UniversalEnvelopingAlgebra.ι ℂ Z)) = UniversalEnvelopingAlgebra.ι ℂ Z
    induction Z using TensorProduct.inductionOn with
    | tmul z X =>
      rw [ι_tmul, ← realGenerator_apply]
      simp only [adj, envelopingFormalAdjoint_smul,
        envelopingFormalAdjoint_realGenerator, envelopingFormalAdjoint_neg, star_star, neg_neg]
    | add V W hV hW => simp only [adj, map_add, envelopingFormalAdjoint_add, hV, hW]
  exact DFunLike.congr_fun h x

/-- Formal adjunction preserves the centre. -/
theorem envelopingFormalAdjoint_mem_center {x : U} (hx : x ∈ Subalgebra.center ℂ U) :
    envelopingFormalAdjoint x ∈ Subalgebra.center ℂ U := by
  apply Subalgebra.mem_center_iff.mpr
  intro y
  conv_lhs => rw [← envelopingFormalAdjoint_involutive y, ← envelopingFormalAdjoint_mul]
  conv_rhs => rw [← envelopingFormalAdjoint_involutive y, ← envelopingFormalAdjoint_mul]
  rw [Subalgebra.mem_center_iff.mp hx]

/-- On the commutative centre, formal adjunction is a ring involution. -/
def envelopingCenterFormalAdjoint : Subalgebra.center ℂ U ≃+* Subalgebra.center ℂ U where
  toFun x := ⟨envelopingFormalAdjoint x.val, envelopingFormalAdjoint_mem_center x.property⟩
  invFun x := ⟨envelopingFormalAdjoint x.val, envelopingFormalAdjoint_mem_center x.property⟩
  left_inv x := Subtype.ext (envelopingFormalAdjoint_involutive x.val)
  right_inv x := Subtype.ext (envelopingFormalAdjoint_involutive x.val)
  map_add' x y := Subtype.ext (envelopingFormalAdjoint_add x.val y.val)
  map_mul' x y := by
    rw [mul_comm x y]
    exact Subtype.ext (envelopingFormalAdjoint_mul y.val x.val)

local notation "Z" => Subalgebra.center ℂ U

/-- The inverse image under formal adjunction of a cofinite centre ideal is cofinite. -/
theorem quotientFinite_comap_envelopingCenterFormalAdjoint (J : Ideal Z)
    [Module.Finite ℂ (Z ⧸ J)] :
    Module.Finite ℂ (Z ⧸ J.comap (envelopingCenterFormalAdjoint (L := L)).toRingHom) := by
  let : Algebra ℝ Z := Algebra.restrictScalars ℝ ℂ Z
  let : IsScalarTower ℝ ℂ Z := IsScalarTower.of_algebraMap_eq (R := ℝ) (S := ℂ) (A := Z) fun _ => rfl
  let p : Z →ₐ[ℝ] Z := {
    (envelopingCenterFormalAdjoint (L := L)).toRingHom with
    commutes' := fun r => by
      apply Subtype.ext
      change envelopingFormalAdjoint (algebraMap ℂ U (r : ℂ)) = algebraMap ℂ U (r : ℂ)
      rw [envelopingFormalAdjoint_algebraMap, Complex.star_def, Complex.conj_ofReal] }
  let : Module.Finite ℝ (Z ⧸ J) := Module.Finite.trans ℂ _
  let : Module.Finite ℝ (Z ⧸ J.comap p.toRingHom) := quotientFinite_comap p J
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (Z ⧸ J.comap p.toRingHom)

end Langlands.Algebra
