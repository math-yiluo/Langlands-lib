import Langlands.Algebra.ComplexLieExtension
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # The Hermitian adjoint of a complexified enveloping algebra -/

noncomputable section

open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Algebra

open Langlands.Archimedean.InfinitesimalCharacter

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

local notation "Lℂ" => ℂ ⊗[ℝ] L
local notation "U" => UniversalEnvelopingAlgebra ℂ Lℂ
local notation "gen" => UniversalEnvelopingAlgebra.ι ℂ (L := Lℂ)

attribute [local instance 100] LieRing.ofAssociativeRing

private def complexificationConjugation : Lℂ →ₗ[ℝ] Lℂ :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

private theorem complexificationConjugation_tmul (c : ℂ) (x : L) :
    complexificationConjugation L (c ⊗ₜ[ℝ] x) = conj c ⊗ₜ[ℝ] x := rfl

private theorem complexificationConjugation_smul (c : ℂ) (x : Lℂ) :
    complexificationConjugation L (c • x) = conj c • complexificationConjugation L x := by
  induction x using TensorProduct.inductionOn with
  | tmul z X => simp only [TensorProduct.smul_tmul', complexificationConjugation_tmul, smul_eq_mul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private theorem complexificationConjugation_lie (x y : Lℂ) :
    complexificationConjugation L ⁅x, y⁆ = ⁅complexificationConjugation L x, complexificationConjugation L y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    induction y using TensorProduct.inductionOn with
    | tmul w Y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, complexificationConjugation_tmul, map_mul]
    | add y y' hy hy' => rw [LieRing.lie_add, map_add, map_add, LieRing.lie_add, hy, hy']
  | add x x' hx hx' => rw [add_lie, map_add, map_add, add_lie, hx, hx']

private def ConjugateOppositeEnveloping := Uᵐᵒᵖ

private instance : Ring (ConjugateOppositeEnveloping L) := inferInstanceAs (Ring Uᵐᵒᵖ)

private instance : Algebra ℂ (ConjugateOppositeEnveloping L) :=
  RingHom.toAlgebra' ((algebraMap ℂ Uᵐᵒᵖ).comp (starRingEnd ℂ) : ℂ →+* ConjugateOppositeEnveloping L)
    (fun c x => Algebra.commutes (R := ℂ) (A := Uᵐᵒᵖ) (conj c) x)

private def adjointGenerators : Lℂ →ₗ⁅ℂ⁆ ConjugateOppositeEnveloping L where
  toFun x := MulOpposite.op (-gen (complexificationConjugation L x))
  map_add' x y := by
    change MulOpposite.op (-gen (complexificationConjugation L (x + y))) = _
    rw [map_add, map_add, neg_add, MulOpposite.op_add]
  map_smul' c x := by
    apply MulOpposite.unop_injective
    change -gen (complexificationConjugation L (c • x)) =
      (-gen (complexificationConjugation L x)) * algebraMap ℂ U (conj c)
    rw [complexificationConjugation_smul, map_smul, ← smul_neg, Algebra.smul_def, Algebra.commutes]
  map_lie' {x y} := by
    apply MulOpposite.unop_injective
    change -gen (complexificationConjugation L ⁅x, y⁆) =
      (-gen (complexificationConjugation L y)) * (-gen (complexificationConjugation L x)) -
      (-gen (complexificationConjugation L x)) * (-gen (complexificationConjugation L y))
    rw [complexificationConjugation_lie, LieHom.map_lie, Ring.lie_def]
    noncomm_ring

private def adjointAlgHom : U →ₐ[ℂ] ConjugateOppositeEnveloping L :=
  UniversalEnvelopingAlgebra.lift ℂ (adjointGenerators L)

/-- The conjugate-linear adjoint `D ↦ D†` sends every real Lie generator to its negative
and reverses the order of every product. -/
def complexifiedEnvelopingAdjoint : U →ₛₗ[starRingEnd ℂ] U where
  toFun u := MulOpposite.unop (adjointAlgHom L u)
  map_add' x y := by
    change MulOpposite.unop (adjointAlgHom L (x + y)) =
      MulOpposite.unop (adjointAlgHom L x) + MulOpposite.unop (adjointAlgHom L y)
    rw [map_add]
    rfl
  map_smul' c x := by
    change MulOpposite.unop (adjointAlgHom L (c • x)) = conj c • MulOpposite.unop (adjointAlgHom L x)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    change MulOpposite.unop (adjointAlgHom L x) * algebraMap ℂ U (conj c) = _
    rw [Algebra.smul_def, Algebra.commutes]

local notation "adj" => complexifiedEnvelopingAdjoint L

@[simp] theorem complexifiedEnvelopingAdjoint_mul (x y : U) : adj (x * y) = adj y * adj x := by
  change MulOpposite.unop (adjointAlgHom L (x * y)) = _
  rw [map_mul]
  rfl

@[simp] theorem complexifiedEnvelopingAdjoint_scalar (c : ℂ) :
    adj (algebraMap ℂ U c) = algebraMap ℂ U (conj c) := by
  change MulOpposite.unop (adjointAlgHom L (algebraMap ℂ U c)) = _
  rw [AlgHom.commutes]
  rfl

@[simp] theorem complexifiedEnvelopingAdjoint_one : adj (1 : U) = 1 := by
  change MulOpposite.unop (adjointAlgHom L 1) = 1
  rw [map_one]
  rfl

private theorem complexifiedEnvelopingAdjoint_generator (x : Lℂ) :
    adj (gen x) = -gen (complexificationConjugation L x) := by
  change MulOpposite.unop (UniversalEnvelopingAlgebra.lift ℂ (adjointGenerators L) (gen x)) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

@[simp] theorem complexifiedEnvelopingAdjoint_real (x : L) :
    adj (gen ((1 : ℂ) ⊗ₜ[ℝ] x)) = -gen ((1 : ℂ) ⊗ₜ[ℝ] x) := by
  rw [complexifiedEnvelopingAdjoint_generator, complexificationConjugation_tmul, map_one]

/-- The adjoint is an involution. -/
theorem complexifiedEnvelopingAdjoint_involutive : Function.Involutive adj := by
  intro u
  induction u using envInduction with
  | algebraMap c => simp only [complexifiedEnvelopingAdjoint_scalar, Complex.conj_conj]
  | ι x =>
    induction x using TensorProduct.inductionOn with
    | tmul c X =>
      simp only [complexifiedEnvelopingAdjoint_generator, complexificationConjugation_tmul, map_neg, neg_neg,
        Complex.conj_conj]
    | add x y hx hy => simp only [map_add, hx, hy]
  | mul u v hu hv => simp only [complexifiedEnvelopingAdjoint_mul, hu, hv]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The adjoint sends actual central elements to central elements. -/
theorem complexifiedEnvelopingAdjoint_mem_center {z : U} (hz : z ∈ Subalgebra.center ℂ U) :
    adj z ∈ Subalgebra.center ℂ U := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro a
  obtain ⟨b, rfl⟩ := (complexifiedEnvelopingAdjoint_involutive L).surjective a
  simpa only [complexifiedEnvelopingAdjoint_mul] using congrArg adj (hz b).symm

end Langlands.Algebra
