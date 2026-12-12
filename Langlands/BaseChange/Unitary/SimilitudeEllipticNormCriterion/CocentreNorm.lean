import Langlands.BaseChange.Unitary.SimilitudeRegularClasses

/-! # The cocentre image of a norm is a norm

Let `D` be an unramified similitude datum with cyclic action `θ`. If `δ` in the upper
similitude group is a norm-preimage of `γ` in the base group (`D.IsNormOf γ δ`), the cocentre
image of `γ` (its determinant and multiplier) is the cyclic norm of the cocentre image of `δ`.
The determinant over the coefficient algebra commutes with base change and with the cyclic
action, and is invariant under ambient conjugation. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- The determinant of a similitude is the determinant of its matrix in coefficient
coordinates. -/
theorem determinant_val {S : Type*} [CommRing S] [TopologicalSpace S]
    (C : SimilitudeModel.{u, v} S n) (g : C.G) :
    (C.determinant g : C.M) = (C.unitary.matrixCoordinates.symm (C.matrixUnit g).val).det :=
  rfl

/-- The determinant commutes with base change of matrices. -/
theorem det_matrixExtend (X : D.base.unitary.R) :
    (D.upper.unitary.matrixCoordinates.symm (D.matrixExtend X)).det =
      D.coefficientExtend (D.base.unitary.matrixCoordinates.symm X).det := by
  have h : D.upper.unitary.matrixCoordinates.symm (D.matrixExtend X) =
      D.coefficientExtend.mapMatrix (D.base.unitary.matrixCoordinates.symm X) :=
    D.upper.unitary.matrixCoordinates.symm_apply_apply _
  rw [h, RingHom.map_det]

/-- The determinant commutes with the cyclic action on matrices. -/
theorem det_matrixAction (X : D.upper.unitary.R) :
    (D.upper.unitary.matrixCoordinates.symm (D.matrixAction X)).det =
      D.coefficientAction (D.upper.unitary.matrixCoordinates.symm X).det := by
  have h : D.upper.unitary.matrixCoordinates.symm (D.matrixAction X) =
      D.coefficientAction.toRingHom.mapMatrix (D.upper.unitary.matrixCoordinates.symm X) :=
    D.upper.unitary.matrixCoordinates.symm_apply_apply _
  rw [h, ← RingHom.map_det]
  rfl

/-- The determinant is invariant under conjugation by an ambient unit. -/
theorem det_conj (h X : D.upper.H) :
    (D.upper.unitary.matrixCoordinates.symm (h * X * h⁻¹).val).det =
      (D.upper.unitary.matrixCoordinates.symm X.val).det := by
  have hinv : (D.upper.unitary.matrixCoordinates.symm h.val).det *
      (D.upper.unitary.matrixCoordinates.symm (h⁻¹).val).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
      Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, Matrix.det_mul, Matrix.det_mul]
  calc _ = (D.upper.unitary.matrixCoordinates.symm X.val).det *
        ((D.upper.unitary.matrixCoordinates.symm h.val).det *
          (D.upper.unitary.matrixCoordinates.symm (h⁻¹).val).det) := by ring
    _ = _ := by rw [hinv, mul_one]

variable [NeZero n]

/-- The determinant of `θ(g)` is the cyclic action on the determinant of `g`. -/
theorem determinant_action (g : D.upper.G) :
    D.upper.determinant (D.action g) =
      Units.mapEquiv D.coefficientAction.toMulEquiv (D.upper.determinant g) := by
  apply Units.ext
  change (D.upper.determinant (D.action g) : D.upper.M) =
    D.coefficientAction (D.upper.determinant g : D.upper.M)
  rw [determinant_val, determinant_val, D.action_matrixUnit]
  exact D.det_matrixAction _

/-- The determinant of the norm is the cyclic norm of the determinant. -/
theorem determinant_norm (δ : D.upper.G) :
    D.upper.determinant (D.norm δ) =
      orderedNorm (Units.mapEquiv D.coefficientAction.toMulEquiv) D.degree
        (D.upper.determinant δ) :=
  orderedNorm_hom D.upper.determinant D.action _ D.determinant_action D.degree δ

/-- **The cocentre image of a norm is a norm.** -/
theorem isCocentreNorm_of_isNormOf {γ : D.base.G} {δ : D.upper.G} (hN : D.IsNormOf γ δ) :
    D.IsCocentreNorm (D.base.cocentreProjection γ) := by
  obtain ⟨hmul, h, hconj⟩ := hN
  refine ⟨D.upper.cocentreProjection δ, ?_, hmul⟩
  apply Units.ext
  change D.coefficientExtend (D.base.determinant γ : D.base.M) =
    ((orderedNorm (Units.mapEquiv D.coefficientAction.toMulEquiv) D.degree
      (D.upper.determinant δ) : D.upper.Mˣ) : D.upper.M)
  rw [← determinant_norm, determinant_val, determinant_val, ← hconj, MulAut.conj_apply,
    det_conj, baseChange_matrixUnit]
  exact (D.det_matrixExtend _).symm


/-- An element of the upper similitude group whose norm is exactly the base change of `γ` is a
norm-preimage of `γ`. -/
theorem isNormOf_of_norm_eq {γ : D.base.G} {b : D.upper.G} (hb : D.norm b = D.baseChange γ) :
    D.IsNormOf γ b := by
  have : Nontrivial D.extension.L :=
    Module.finrank_pos_iff.mp (D.cyclic.2.1.symm ▸ D.cyclic.pos)
  refine ⟨?_, 1, by rw [map_one, MulAut.one_apply, hb]⟩
  have h := congrArg D.upper.multiplier hb
  rw [D.norm_multiplier] at h
  apply Units.ext
  apply (algebraMap F D.extension.L).injective
  exact (congrArg Units.val h).symm

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
