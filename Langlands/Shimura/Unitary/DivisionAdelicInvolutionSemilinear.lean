import Langlands.GroupScheme.FiniteAlgebraSemilinearInvolution
import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof

/-! # Clozel's involution as a semilinear map over the CM field

The automorphism `divisionAdelicInvolution D` of the adelic points of the division group is
defined by scalar extension of the second-kind involution of `D` over the totally real
subfield. Over the CM field `E` the same involution is semilinear for complex conjugation, and
`divisionAdelicInvolution D` is the unit point isomorphism induced by the conjugation of the
adeles of `E` together with this semilinear involution. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Shimura
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E₀ E A n)

/-- The second-kind involution of `D`, viewed as a multiplication-reversing involution of the
`E`-algebra `A` that is semilinear for complex conjugation of `E`. -/
def semilinearInvolution : FiniteAlgebraUnits.SemilinearInvolution E A where
  conj := (cmConjugation E₀ E).toRingEquiv
  conj_conj := cmConjugation_involutive E₀ E
  toAddMonoidHom := D.involution.linear.toAddMonoidHom
  map_one := D.involution.map_one
  map_mul := D.involution.map_mul
  map_smul e a := by
    change D.involution (e • a) = cmConjugation E₀ E e • D.involution a
    rw [Algebra.smul_def, D.involution.apply_mul, D.onCenter, ← Algebra.commutes,
      ← Algebra.smul_def]
  involutive := D.involution.involutive

omit [NumberField E₀] [IsScalarTower E₀ E A] in
@[simp] theorem semilinearInvolution_apply (a : A) :
    semilinearInvolution D a = D.involution a := rfl

variable (E₀ E) in
/-- Complex conjugation of the adeles of the CM field `E`. -/
abbrev adelesConj : Adeles E ≃+* Adeles E := adeleEquiv (cmConjugation E₀ E).toRingEquiv

omit [NumberField E₀] [IsScalarTower E₀ E A] in
theorem isConjCompatible_adelesConj :
    (semilinearInvolution D).IsConjCompatible (adelesConj E₀ E).toRingHom := fun e =>
  adeleEquiv_diagonal (cmConjugation E₀ E).toRingEquiv e

variable (E₀ E) in
theorem adelesConj_adeleInclusion (x : Adeles E₀) :
    adelesConj E₀ E (adeleInclusion x) = adeleInclusion x :=
  Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof.adeleEquiv_adeleInclusion
    (cmConjugation E₀ E) x

variable [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

variable (E₀ E A) in
/-- The scalar-extension comparison `𝔸_{E₀} ⊗_{E₀} A ≃ 𝔸_E ⊗_E A` through both balanced tensor
identifications and the canonical adelic base change map. -/
def divisionTensorAdelesEquiv : Adeles E₀ ⊗[E₀] A ≃ₐ[E₀] Adeles E ⊗[E] A :=
  let e₁ := Algebra.TensorProduct.comm E₀ (Adeles E₀) A
  let e₂ := (Algebra.TensorProduct.rid E E A).restrictScalars E₀
  let e₃ : A ⊗[E₀] Adeles E₀ ≃ₐ[E₀] (A ⊗[E] E) ⊗[E₀] Adeles E₀ :=
    Algebra.TensorProduct.congr e₂.symm (AlgEquiv.refl : Adeles E₀ ≃ₐ[E₀] Adeles E₀)
  let e₄ := (Algebra.TensorProduct.assoc E₀ E E (A := A) E (Adeles E₀)).restrictScalars E₀
  let e₅ : A ⊗[E] (E ⊗[E₀] Adeles E₀) ≃ₐ[E] A ⊗[E] Adeles E :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[E] A) (numberFieldAdeleTensorEquiv E₀ E)
  e₁.trans (e₃.trans (e₄.trans ((e₅.trans
    (Algebra.TensorProduct.comm E A (Adeles E))).restrictScalars E₀)))

omit [IsTotallyReal E₀] [IsTotallyComplex E] [Algebra.IsQuadraticExtension E₀ E] in
theorem divisionTensorAdelesEquiv_tmul (x : Adeles E₀) (a : A) :
    divisionTensorAdelesEquiv E₀ E A (x ⊗ₜ[E₀] a) = adeleInclusion x ⊗ₜ[E] a := by
  change (algebraMap E (Adeles E) 1 * adeleInclusion x) ⊗ₜ[E] a = _
  rw [map_one, one_mul]

/-- Scalar extension of the involution over `E₀` corresponds to the semilinear tensor map over
`E` for the conjugation of the adeles. -/
theorem divisionTensorAdelesEquiv_baseChange (y : Adeles E₀ ⊗[E₀] A) :
    divisionTensorAdelesEquiv E₀ E A (D.involution.baseChange (Adeles E₀) y) =
      (semilinearInvolution D).tensorMap (adelesConj E₀ E).toRingHom
        (isConjCompatible_adelesConj D) (divisionTensorAdelesEquiv E₀ E A y) := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' =>
    rw [AlgebraInvolution.apply_add, map_add, hy, hy', map_add, map_add]
  | tmul x a =>
    rw [AlgebraInvolution.baseChange_tmul, divisionTensorAdelesEquiv_tmul,
      divisionTensorAdelesEquiv_tmul, FiniteAlgebraUnits.SemilinearInvolution.tensorMap_tmul]
    change _ = adelesConj E₀ E (adeleInclusion x) ⊗ₜ[E] D.involution a
    rw [adelesConj_adeleInclusion]

variable [FiniteDimensional E A]

/-- Clozel's involution `x ↦ σ(x)⁻¹` is the unit point isomorphism induced by complex
conjugation of the adeles of `E` and the semilinear involution of `A`. -/
theorem divisionAdelicInvolution_apply
    (x : AdelicGroupPoints E (divisionGroup (E := E) (A := A))) :
    divisionAdelicInvolution D x =
      (semilinearInvolution D).pointsEquiv (Module.finBasis E A) (adelesConj E₀ E)
        (isConjCompatible_adelesConj D) x := by
  let ψ := divisionTensorAdelesEquiv E₀ E A
  let e := (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)
    (CommAlgCat.of E (Adeles E))).trans (Units.mapEquiv ψ.symm.toRingEquiv.toMulEquiv)
  have h : divisionAdelicInvolution D x =
      e.symm ((D.involution.baseChange (Adeles E₀)).inverseUnits (e x)) := rfl
  rw [h]
  apply (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)
    (CommAlgCat.of E (Adeles E))).injective
  rw [FiniteAlgebraUnits.SemilinearInvolution.affinePointsEquiv_pointsEquiv]
  rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  apply Units.ext
  rw [FiniteAlgebraUnits.SemilinearInvolution.unitsHom_val]
  change ψ (D.involution.baseChange (Adeles E₀)
    (ψ.symm (((FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)
      (CommAlgCat.of E (Adeles E)) x)⁻¹ : (Adeles E ⊗[E] A)ˣ) : Adeles E ⊗[E] A))) = _
  rw [divisionTensorAdelesEquiv_baseChange, AlgEquiv.apply_symm_apply]

/-- As a map, Clozel's involution is the induced unit point isomorphism. -/
theorem divisionAdelicInvolution_eq :
    divisionAdelicInvolution D =
      (semilinearInvolution D).pointsEquiv (Module.finBasis E A) (adelesConj E₀ E)
        (isConjCompatible_adelesConj D) :=
  MulEquiv.ext (divisionAdelicInvolution_apply D)

end Langlands.Shimura.HarrisClozel
