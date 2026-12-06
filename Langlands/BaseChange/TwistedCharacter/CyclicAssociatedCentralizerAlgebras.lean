import Langlands.Algebra.BaseChangeElementCentralizer
import Langlands.BaseChange.TwistedCharacter.CyclicNormFixedAlgebra
import Mathlib.RingTheory.MatrixAlgebra

/-! # Common scalar extension of the centralizer algebras at a cyclic norm -/

noncomputable section

open scoped TensorProduct

namespace Langlands.BaseChange

open Langlands.CentralSimple Langlands.JacquetLanglands

section Centralizers

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- An algebra equivalence restricts to the commutants of corresponding elements. -/
def elementCentralizerCongr (e : A ≃ₐ[R] B) (a : A) :
    Subalgebra.centralizer R {a} ≃ₐ[R] Subalgebra.centralizer R {e a} := by
  have h (x : A) : e x ∈ Subalgebra.centralizer R {e a} ↔ x ∈ Subalgebra.centralizer R {a} := by
    simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      ← map_mul, e.injective.eq_iff]
  refine {
    toFun := fun x => ⟨e x.val, (h x.val).mpr x.property⟩
    invFun := fun y => ⟨e.symm y.val, (h (e.symm y.val)).mp (by simpa only [e.apply_symm_apply]
      using y.property)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
    map_mul' := fun x y => Subtype.ext (map_mul e x.val y.val)
    map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
    commutes' := fun r => Subtype.ext (e.commutes r) }

@[simp] theorem elementCentralizerCongr_apply (e : A ≃ₐ[R] B) (a : A)
    (x : Subalgebra.centralizer R {a}) :
    (elementCentralizerCongr e a x).val = e x.val := rfl

end Centralizers

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {n l : ℕ} {σ : E ≃ₐ[F] E}

/-- The ordinary adjoint fixed algebra is the matrix commutant. -/
theorem ordinaryFixedAlgebra_eq_centralizer (x : GeneralLinear n F) :
    adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) x) =
      Subalgebra.centralizer F {x.val} := by
  ext X
  change x.val * X * (x⁻¹ : GeneralLinear n F).val = X ↔
    X ∈ Subalgebra.centralizer F {x.val}
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    have he := congrArg (fun Y : Matrix (Fin n) (Fin n) F => Y * x.val) h
    rwa [mul_assoc, Units.inv_mul, mul_one] at he
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

/-- Flat scalar extension of a matrix commutant agrees with the commutant of the
matrix obtained by extending its coefficients. -/
def matrixCentralizerBaseChangeEquiv (x : GeneralLinear n F) :
    E ⊗[F] (Subalgebra.centralizer F {x.val}) ≃ₐ[E]
      Subalgebra.centralizer E {(baseChange F E n x).val} :=
  let e : E ⊗[F] Matrix (Fin n) (Fin n) F ≃ₐ[E] Matrix (Fin n) (Fin n) E :=
    { toRingEquiv := (matrixEquivTensor (Fin n) F E).symm.toRingEquiv
      commutes' t := by
        change (matrixEquivTensor (Fin n) F E).symm (t ⊗ₜ[F] (1 : Matrix (Fin n) (Fin n) F)) = _
        rw [matrixEquivTensor_apply_symm]
        simp [Algebra.algebraMap_eq_smul_one] }
  have hx : e (1 ⊗ₜ[F] x.val) = (baseChange F E n x).val := by
    change (matrixEquivTensor (Fin n) F E).symm (1 ⊗ₜ[F] x.val) = _
    rw [matrixEquivTensor_apply_symm, one_smul]
    rfl
  (baseChangeElementCentralizer E x.val).trans
    ((elementCentralizerCongr e (1 ⊗ₜ[F] x.val)).trans
      (Subalgebra.equivOfEq _ _ (by rw [hx])))

@[simp] theorem matrixCentralizerBaseChangeEquiv_tmul (x : GeneralLinear n F)
    (t : E) (Y : Subalgebra.centralizer F {x.val}) :
    (matrixCentralizerBaseChangeEquiv (E := E) x (t ⊗ₜ[F] Y)).val =
      t • Y.val.map (algebraMap F E) := by
  rfl

/-- A chosen conjugator in norm association identifies the scalar extensions of
the twisted fixed algebra and the ordinary commutant. -/
def cyclicAssociatedCentralizerEquiv (hσ : IsCyclicAlgebra σ l) (δ : GeneralLinear n E)
    (x : GeneralLinear n F) (a : GeneralLinear n E)
    (ha : a⁻¹ * cyclicNorm σ l δ * a = baseChange F E n x) :
    E ⊗[F] adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ) ≃ₐ[E]
      E ⊗[F] (Subalgebra.centralizer F {x.val}) :=
  let e := twistedAdjointAlgEquiv (1 : E ≃ₐ[E] E) a⁻¹
  have h : e (cyclicNorm σ l δ).val = (baseChange F E n x).val := by
    have hv := congrArg Units.val ha
    change (a⁻¹ : GeneralLinear n E).val * (cyclicNorm σ l δ).val * a.val = _
    exact hv
  (twistedFixedBaseChangeEquiv hσ δ).trans
    ((elementCentralizerCongr e (cyclicNorm σ l δ).val).trans
      ((Subalgebra.equivOfEq _ _ (by rw [h])).trans
        (matrixCentralizerBaseChangeEquiv x).symm))

/-- On pure tensors the comparison is conjugation by the norm conjugator in
the coefficient-extended matrix coordinates. -/
theorem cyclicAssociatedCentralizerEquiv_tmul (hσ : IsCyclicAlgebra σ l) (δ : GeneralLinear n E)
    (x : GeneralLinear n F) (a : GeneralLinear n E)
    (ha : a⁻¹ * cyclicNorm σ l δ * a = baseChange F E n x)
    (t : E) (Y : adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ)) :
    (matrixCentralizerBaseChangeEquiv x
      (cyclicAssociatedCentralizerEquiv hσ δ x a ha (t ⊗ₜ[F] Y))).val =
      (a⁻¹ : GeneralLinear n E).val * (t • Y.val) * a.val := by
  simp only [cyclicAssociatedCentralizerEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  change twistedAdjointAlgEquiv (1 : E ≃ₐ[E] E) a⁻¹
    (twistedFixedBaseChangeEquiv hσ δ (t ⊗ₜ[F] Y)).val = _
  rw [twistedFixedBaseChangeEquiv_tmul]
  rfl

end Langlands.BaseChange
