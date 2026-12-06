import Langlands.BaseChange.TwistedCharacter.CyclicAlgebraFixedDescent
import Langlands.BaseChange.TwistedCharacter.AdjointFixedSpace

/-! # The twisted fixed algebra is a form of the cyclic norm commutant -/

noncomputable section

open scoped TensorProduct

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {n l : ℕ} {σ : E ≃ₐ[F] E}

local notation "Mat" => Matrix (Fin n) (Fin n) E

variable (hσ : IsCyclicAlgebra σ l) (δ : GeneralLinear n E)

/-- The matrix commutant of the cyclic norm over the extension field. -/
abbrev cyclicNormCommutant (σ : E ≃ₐ[F] E) (l : ℕ) (δ : GeneralLinear n E) :
    Subalgebra E Mat :=
  Subalgebra.centralizer E {(cyclicNorm σ l δ).val}

local notation "C" => cyclicNormCommutant σ l δ
local notation "α" => twistedAdjointAlgEquiv σ δ
local notation "N" => cyclicNorm σ l δ

include hσ in
private theorem adjointPow_eq_normConj (X : Mat) :
    (α ^ l) X = (N).val * X * (N⁻¹ : GeneralLinear n E).val := by
  let e : (Mat ≃ₐ[F] Mat) →* (Mat ≃ₗ[F] Mat) :=
    { toFun := AlgEquiv.toLinearEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  change e (α ^ l) X = _
  rw [map_pow, show e α = twistedMatrixConj σ δ from rfl, twistedMatrixConj_pow,
    hσ.pow_eq_one, twistedMatrixConj_apply]
  rfl

include hσ in
private theorem adjointPow_fixed_iff (X : Mat) : (α ^ l) X = X ↔ X ∈ C := by
  simp only [adjointPow_eq_normConj hσ δ, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  constructor
  · intro h
    have he := congrArg (fun Z : Mat => Z * (N).val) h
    rw [mul_assoc, Units.inv_mul, mul_one] at he
    exact he
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

include hσ in
/-- The twisted adjoint preserves the norm commutant and restricts to an automorphism. -/
def cyclicNormCommutantAdjoint : C ≃ₐ[F] C := by
  let : Module.Finite F E := hσ.1
  let : Module.Finite F Mat := Module.Finite.trans E Mat
  let C₀ := (C).restrictScalars F
  let : Module.Finite F C := Module.Finite.of_injective C₀.val.toLinearMap Subtype.val_injective
  let f : C →ₐ[F] C := ((α).toAlgHom.comp C₀.val).codRestrict C₀ fun X => by
      change α X.val ∈ C
      apply (adjointPow_fixed_iff hσ δ _).mp
      have h := (adjointPow_fixed_iff hσ δ X.val).mpr X.property
      have hcomm := (Commute.refl α).pow_left l
      calc
        (α ^ l) (α X.val) = α ((α ^ l) X.val) :=
          congrArg (fun a : Mat ≃ₐ[F] Mat => a X.val) hcomm.eq
        _ = α X.val := congrArg (fun Y : Mat => α Y) h
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext ((α).injective (congrArg Subtype.val he))
  exact AlgEquiv.ofBijective f ⟨hf, LinearMap.injective_iff_surjective.mp
    (show Function.Injective f.toLinearMap from hf)⟩

@[simp] theorem cyclicNormCommutantAdjoint_apply (X : C) :
    (cyclicNormCommutantAdjoint hσ δ X).val = α X.val := rfl

local notation "β" => cyclicNormCommutantAdjoint hσ δ

theorem cyclicNormCommutantAdjoint_pow_apply (k : ℕ) (X : C) :
    ((β ^ k) X).val = (α ^ k) X.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' β, pow_succ' α, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      cyclicNormCommutantAdjoint_apply, ih]

theorem cyclicNormCommutantAdjoint_pow_eq_one : β ^ l = 1 := by
  apply AlgEquiv.ext
  intro X
  apply Subtype.ext
  exact (cyclicNormCommutantAdjoint_pow_apply hσ δ l X).trans
    ((adjointPow_fixed_iff hσ δ X.val).mpr X.property)

theorem cyclicNormCommutantAdjoint_smul (t : E) (X : C) :
    β (t • X) = σ t • β X := by
  apply Subtype.ext
  change twistedMatrixConj σ δ (t • X.val) = σ t • twistedMatrixConj σ δ X.val
  have hm : σ.mapMatrix (t • X.val) = σ t • σ.mapMatrix X.val := by
    ext i j
    change σ (t * X.val i j) = σ t * σ (X.val i j)
    exact map_mul σ _ _
  rw [twistedMatrixConj_apply, twistedMatrixConj_apply, hm, Matrix.mul_smul, Matrix.smul_mul]

/-- Every fixed matrix of the twisted adjoint belongs to the norm commutant.
Inclusion identifies the fixed algebras for the full and the restricted adjoints. -/
def twistedFixedNormCommutantEquiv :
    adjointFixedAlgebra α ≃ₐ[F] adjointFixedAlgebra β where
  toFun X := by
    have hX : α X.val = X.val := X.property
    have hpow (k : ℕ) : (α ^ k) X.val = X.val := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ' α, AlgEquiv.mul_apply, ih, hX]
    let Y : C := ⟨X.val, (adjointPow_fixed_iff hσ δ X.val).mp (hpow l)⟩
    exact ⟨Y, Subtype.ext ((cyclicNormCommutantAdjoint_apply hσ δ Y).trans hX)⟩
  invFun Y := ⟨Y.val.val, by
    change α Y.val.val = Y.val.val
    have h := congrArg (fun X : C => X.val) (show β Y.val = Y.val from Y.property)
    rwa [cyclicNormCommutantAdjoint_apply] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Scalar extension of the twisted fixed algebra is the matrix commutant of the norm. -/
def twistedFixedBaseChangeEquiv : E ⊗[F] adjointFixedAlgebra α ≃ₐ[E] C :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E)
    (twistedFixedNormCommutantEquiv hσ δ)).trans
    (cyclicFixedAlgEquiv hσ β (cyclicNormCommutantAdjoint_pow_eq_one hσ δ)
      (cyclicNormCommutantAdjoint_smul hσ δ))

@[simp] theorem twistedFixedBaseChangeEquiv_tmul (t : E) (X : adjointFixedAlgebra α) :
    (twistedFixedBaseChangeEquiv hσ δ (t ⊗ₜ[F] X)).val = t • X.val := by
  simp [twistedFixedBaseChangeEquiv, twistedFixedNormCommutantEquiv]

end Langlands.BaseChange
