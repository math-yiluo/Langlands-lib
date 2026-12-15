import Langlands.LocalFactor.WeilDeligne
import Langlands.LocalFactor.InvariantsDual
import Langlands.WeilDeligne.Dual
import Langlands.WeilDeligne.Invariants
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The perfect pairing of monodromy quotients -/

noncomputable section
open Langlands.LocalFactor Langlands.LocalFactor.WeilDeligne
namespace Langlands.Endoscopy.LocalFactor

universe u v w
variable {K : Type u} [Field K] {G : Type v} [Group G] {ν : G →* Kˣ}
  (A : WeilDeligneRepresentation.{u,v,w} K G ν) (I : Subgroup G) [I.Normal]
  (hν : ∀ i : I, ν i = 1)

/-- Monodromy induces an embedding of the quotient back into the fixed space. -/
def monodromyEmbedding : quotientRepresentation A I →ₗ[K] inertiaRepresentation A I :=
  (kernelInInvariants A I).liftQ (A.invariants I hν).monodromy (by
    intro x hx
    exact Subtype.ext (show A.monodromy x.val = 0 from hx))

theorem monodromyEmbedding_injective : Function.Injective (monodromyEmbedding A I hν) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  intro x hx
  exact congrArg Subtype.val (show (A.invariants I hν).monodromy x = 0 from hx)

/-- The pairing of the two actual quotients is induced by `ℓ (N x)`. -/
def quotientPairing : quotientRepresentation A.dual I →ₗ[K]
    Module.Dual K (quotientRepresentation A I) :=
  (kernelInInvariants A.dual I).liftQ
    ((monodromyEmbedding A I hν).dualMap.comp
      (FiniteRepresentation.invariantsDualRestriction I A.toFiniteRepresentation).toLinearMap) (by
    intro ℓ hℓ
    change -A.monodromy.dualMap ℓ.val = 0 at hℓ
    apply (kernelInInvariants A I).quot_hom_ext
    intro x
    exact LinearMap.congr_fun (neg_eq_zero.mp hℓ) x.val)

theorem quotientPairing_apply (ℓ : inertiaRepresentation A.dual I) (x : inertiaRepresentation A I) :
    quotientPairing A I hν ((kernelInInvariants A.dual I).mkQ ℓ)
      ((kernelInInvariants A I).mkQ x) = (show Module.Dual K A from ℓ.val) (A.monodromy x.val) := rfl

variable [CharZero K] (hf : (Set.range (A.representation.comp I.subtype)).Finite)

include hf hν in
theorem quotientPairing_bijective : Function.Bijective (quotientPairing A I hν) := by
  have hb := FiniteRepresentation.invariantsDualRestriction_bijective I A.toFiniteRepresentation hf
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply Submodule.ker_liftQ_eq_bot
    intro ℓ hℓ
    rw [mem_kernelInInvariants]
    suffices he : (A.dual.invariants I hν).monodromy ℓ = 0 from congrArg Subtype.val he
    apply hb.1
    apply LinearMap.ext
    intro x
    change -(show Module.Dual K A from ℓ.val) (A.monodromy x.val) = 0
    apply neg_eq_zero.mpr
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hℓ) ((kernelInInvariants A I).mkQ x)
  · obtain ⟨_, hs⟩ := hb
    intro f
    obtain ⟨g, rfl⟩ := LinearMap.dualMap_surjective_of_injective
      (monodromyEmbedding_injective A I hν) f
    obtain ⟨ℓ, rfl⟩ := hs g
    exact ⟨(kernelInInvariants A.dual I).mkQ ℓ, rfl⟩

/-- The dual monodromy quotient identifies with the dual of the quotient,
with the inverse norm twist in the action. -/
def quotientDualEquiv : quotientRepresentation A.dual I ≃ₗ[K]
    Module.Dual K (quotientRepresentation A I) :=
  LinearEquiv.ofBijective _ (quotientPairing_bijective A I hν hf)

theorem quotientDualEquiv_conj (g : G) :
    (quotientDualEquiv A I hν hf).conj (quotientOperator A.dual I g) =
      ((ν g : K)⁻¹ • quotientOperator A I g⁻¹).dualMap := by
  let e := quotientDualEquiv A I hν hf
  apply LinearMap.ext
  intro f
  obtain ⟨y, rfl⟩ := e.surjective f
  change e.conj _ (e y) = _
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  obtain ⟨ℓ, rfl⟩ := (kernelInInvariants A.dual I).mkQ_surjective y
  apply (kernelInInvariants A I).quot_hom_ext
  intro x
  let l : Module.Dual K A := ℓ.val
  change l (A.representation g⁻¹ (A.monodromy x.val)) =
    l (A.monodromy ((ν g : K)⁻¹ • A.representation g⁻¹ x.val))
  have h := LinearMap.congr_fun (A.covariance g⁻¹) (A.representation g⁻¹ x.val)
  simp only [inv_inv, Module.End.mul_apply, ← Module.End.mul_apply (A.representation g),
    ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, map_inv, Units.val_inv_eq_inv_val,
    LinearMap.smul_apply] at h
  rw [map_smul, h]

include hf hν in
/-- The quotient Euler polynomial on the original side equals the determinant
correction times the reflected quotient Euler polynomial on the dual side. -/
theorem quotient_euler_reflection (g : G) (z : Kˣ) :
    (Langlands.LocalFactor.eulerPolynomial (quotientOperator A I g)).eval (z : K) =
      (quotientCorrectionValue A I g z : K) *
      (Langlands.LocalFactor.eulerPolynomial (quotientOperator A.dual I g)).eval
        ((ν g : K) * (z : K)⁻¹) := by
  have hd := eulerPolynomial_conj (quotientDualEquiv A I hν hf) (quotientOperator A.dual I g)
  rw [quotientDualEquiv_conj] at hd
  rw [← hd, eulerPolynomial_eval, eulerPolynomial_eval, quotientCorrectionValue_det]
  have hdual : (1 - ((ν g : K) * (z : K)⁻¹) •
        ((ν g : K)⁻¹ • quotientOperator A I g⁻¹).dualMap) =
      (1 - (z : K)⁻¹ • quotientOperator A I g⁻¹).dualMap := by
    ext f x
    simp [← mul_assoc]
    left
    rw [mul_right_comm, mul_inv_cancel₀ (ν g).ne_zero, one_mul]
  rw [hdual, LinearMap.det_dualMap, ← map_mul]
  congr 1
  have hm : quotientOperator A I g * quotientOperator A I g⁻¹ = 1 := by
    unfold quotientOperator
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [mul_sub, mul_one, smul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
    hm, smul_smul, mul_inv_cancel₀ z.ne_zero, one_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]

end Langlands.Endoscopy.LocalFactor
