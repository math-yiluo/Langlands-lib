import Langlands.Algebra.EnvelopingCharacterShift
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! # A polynomial annihilator for a shifted element in a finite centre quotient -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.EnvelopingCharacterShift

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "P" => MvPolynomial L ℂ

private def evalShiftTensor (μ : L →ₗ[ℂ] ℂ) : P ⊗[ℂ] U →ₐ[ℂ] U :=
  (Algebra.TensorProduct.lid ℂ U).toAlgHom.comp
    (Algebra.TensorProduct.map (MvPolynomial.aeval (fun X : L => μ X)) (AlgHom.id ℂ U))

@[simp] private theorem evalShiftTensor_tmul (μ : L →ₗ[ℂ] ℂ) (p : P) (a : U) :
    evalShiftTensor μ (p ⊗ₜ[ℂ] a) = MvPolynomial.aeval (fun X : L => μ X) p • a := by
  simp [evalShiftTensor]

private theorem exists_shiftTensor (a : U) :
    ∃ t : P ⊗[ℂ] U, ∀ (μ : L →ₗ[ℂ] ℂ) (hμ : ∀ X Y, μ ⁅X, Y⁆ = 0),
      evalShiftTensor μ t = shift μ hμ a := by
  have hsurj : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ L) :=
    RingCon.mkₐ_surjective (α := ℂ) (UniversalEnvelopingAlgebra.ringCon ℂ L)
  obtain ⟨x, rfl⟩ := hsurj a
  induction x using TensorAlgebra.induction with
  | algebraMap c =>
    exact ⟨algebraMap ℂ _ c, fun μ hμ => by simp only [AlgHom.commutes]⟩
  | «ι» X =>
    refine ⟨1 ⊗ₜ[ℂ] UniversalEnvelopingAlgebra.ι ℂ X + MvPolynomial.X X ⊗ₜ[ℂ] (1 : U),
      fun μ hμ => ?_⟩
    change _ = shift μ hμ (UniversalEnvelopingAlgebra.ι ℂ X)
    rw [shift_ι]
    simp [Algebra.algebraMap_eq_smul_one]
  | mul x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s * t, fun μ hμ => by simp only [map_mul, hs μ hμ, ht μ hμ]⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, fun μ hμ => by simp only [map_add, hs μ hμ, ht μ hμ]⟩

/-- Any scalar linear observation of a shifted enveloping element is a polynomial in
the values of the shifting form on the Lie algebra. -/
theorem exists_mvPolynomial_shift_apply (a : U) (ℓ : U →ₗ[ℂ] ℂ) :
    ∃ p : P, ∀ (μ : L →ₗ[ℂ] ℂ) (hμ : ∀ X Y, μ ⁅X, Y⁆ = 0),
      MvPolynomial.aeval (fun X : L => μ X) p = ℓ (shift μ hμ a) := by
  obtain ⟨t, ht⟩ := exists_shiftTensor a
  suffices ∃ p : P, ∀ μ : L →ₗ[ℂ] ℂ,
      MvPolynomial.aeval (fun X : L => μ X) p = ℓ (evalShiftTensor μ t) by
    obtain ⟨p, hp⟩ := this
    exact ⟨p, fun μ hμ => (hp μ).trans (congrArg ℓ (ht μ hμ))⟩
  clear ht a
  induction t using TensorProduct.inductionOn with
  | tmul p v =>
    exact ⟨MvPolynomial.C (ℓ v) * p, fun μ => by simp [mul_comm]⟩
  | add s t hs ht =>
    obtain ⟨p, hp⟩ := hs
    obtain ⟨q, hq⟩ := ht
    exact ⟨p + q, fun μ => by simp only [map_add, hp μ, hq μ]⟩

variable {D : Type*} [CommRing D] [Algebra ℂ D] [Module.Finite ℂ D]

/-- In a finite-dimensional commutative image of the centre, a fixed shifted central
element satisfies a monic polynomial with coefficients polynomial in the shift values.
Its specialized constant coefficient is nonzero wherever the shifted image is the identity. -/
def EnvelopingCenterShiftCharpolyStatement : Prop :=
  ∀ {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {D : Type*} [CommRing D] [Algebra ℂ D] [Module.Finite ℂ D]
    (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] D)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)),
    ∃ q : Polynomial (MvPolynomial L ℂ), q.Monic ∧
      ∀ (μ : L →ₗ[ℂ] ℂ) (hμ : ∀ X Y, μ ⁅X, Y⁆ = 0),
        let a := π (centerShift μ hμ z)
        let qμ := q.map (MvPolynomial.aeval (fun X : L => μ X)).toRingHom
        Polynomial.aeval a qμ = 0 ∧ (a = 1 → qμ.coeff 0 ≠ 0)

theorem envelopingCenterShiftCharpoly : EnvelopingCenterShiftCharpolyStatement := by
  classical
  intro L _ _ D _ _ _ π z
  let b := Module.Free.chooseBasis ℂ D
  let matrix (a : D) := LinearMap.toMatrix b b (Algebra.lmul ℂ D a)
  let ZS := (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)).toSubmodule
  let entry (i j : Module.Free.ChooseBasisIndex ℂ D) : ZS →ₗ[ℂ] ℂ :=
    { toFun := fun w => matrix (π w) i j
      map_add' := fun w v => by simp [matrix]
      map_smul' := fun c w => by simp [matrix] }
  choose entryExt hext using fun i j => LinearMap.exists_extend (p := ZS) (entry i j)
  choose polynomial hpolynomial using fun i j => exists_mvPolynomial_shift_apply z.val (entryExt i j)
  let M : Matrix (Module.Free.ChooseBasisIndex ℂ D) _ (MvPolynomial L ℂ) :=
    fun i j => polynomial i j
  refine ⟨M.charpoly, M.charpoly_monic, fun μ hμ => ?_⟩
  have hM : M.map (MvPolynomial.aeval (fun X : L => μ X)).toRingHom =
      matrix (π (centerShift μ hμ z)) := by
    ext i j
    change MvPolynomial.aeval (fun X : L => μ X) (polynomial i j) = entry i j (centerShift μ hμ z)
    rw [hpolynomial i j μ hμ, ← hext i j]
    rfl
  rw [← Matrix.charpoly_map, hM]
  constructor
  · exact Algebra.aeval_self_charpoly_lmul (π (centerShift μ hμ z))
  · intro h
    rw [h]
    change (Algebra.lmul ℂ D (1 : D)).charpoly.coeff 0 ≠ 0
    rw [map_one, LinearMap.charpoly_one, Polynomial.coeff_zero_eq_eval_zero]
    simp

end Langlands.Algebra.EnvelopingCharacterShift
