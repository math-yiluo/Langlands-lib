import Langlands.Shimura.Unitary.UnitaryLocalPoints
import Langlands.Shimura.Unitary.UnitaryTwistedNormBaseChange
import Langlands.Global.NumberFieldAdeleTensorComparison

/-! # Adelic coordinates on the rational unitary group of a CM datum

For a CM datum `D : CentralSimpleUnitaryData E F A n`, the adelic points of the rational unitary
group `G₀ = D.rationalUnitaryGroupScheme` are identified with the unitary units of
`𝔸_E ⊗_E A` for the scalar extension of the involution of `D` over the totally real field `E`,
and its rational points with the unitary units of `A`. Under these identifications the image of
a rational point `g` is `1 ⊗ g`. These are the coordinates in which the Library describes the
unitary conjugacy classes inside an adelic conjugacy class of `A`. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Tensor

variable (E A : Type) [Field E] [NumberField E] [Ring A] [Algebra E A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [Algebra ℚ (Adeles E)]

/-- **The comparison `𝔸_ℚ ⊗_ℚ A ≃ 𝔸_E ⊗_E A`** for an `E`-algebra `A`: the balanced tensor
identifications together with the canonical isomorphism `E ⊗_ℚ 𝔸_ℚ ≃ 𝔸_E`
(`numberFieldAdeleTensorEquiv`). -/
def rationalTensorAdelesEquiv : Adeles ℚ ⊗[ℚ] A ≃ₐ[ℚ] Adeles E ⊗[E] A :=
  let e₁ := Algebra.TensorProduct.comm ℚ (Adeles ℚ) A
  let e₂ := (Algebra.TensorProduct.rid E E A).restrictScalars ℚ
  let e₃ : A ⊗[ℚ] Adeles ℚ ≃ₐ[ℚ] (A ⊗[E] E) ⊗[ℚ] Adeles ℚ :=
    Algebra.TensorProduct.congr e₂.symm (AlgEquiv.refl : Adeles ℚ ≃ₐ[ℚ] Adeles ℚ)
  let e₄ := (Algebra.TensorProduct.assoc ℚ E E (A := A) E (Adeles ℚ)).restrictScalars ℚ
  let e₅ : A ⊗[E] (E ⊗[ℚ] Adeles ℚ) ≃ₐ[E] A ⊗[E] Adeles E :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[E] A) (numberFieldAdeleTensorEquiv ℚ E)
  e₁.trans (e₃.trans (e₄.trans ((e₅.trans
    (Algebra.TensorProduct.comm E A (Adeles E))).restrictScalars ℚ)))

/-- On pure tensors the comparison is `x ⊗ a ↦ x ⊗ a`, with `x` included in `𝔸_E`. -/
theorem rationalTensorAdelesEquiv_tmul (x : Adeles ℚ) (a : A) :
    rationalTensorAdelesEquiv E A (x ⊗ₜ[ℚ] a) = adeleInclusion x ⊗ₜ[E] a := by
  change (algebraMap E (Adeles E) 1 * adeleInclusion x) ⊗ₜ[E] a = _
  rw [_root_.map_one, one_mul]

/-- For `y ∈ ℚ ⊗_ℚ A`, the comparison sends the image of `y` in `𝔸_ℚ ⊗_ℚ A` to `1 ⊗ y`, with
`y` viewed in `A`. -/
theorem rationalTensorAdelesEquiv_changeCoefficients (y : ℚ ⊗[ℚ] A) :
    rationalTensorAdelesEquiv E A (AlgebraInvolution.changeCoefficients (A := A)
      (Algebra.ofId ℚ (Adeles ℚ)) y) = (1 : Adeles E) ⊗ₜ[E] Algebra.TensorProduct.lid ℚ A y := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, TensorProduct.tmul_add]
  | tmul r a =>
    rw [AlgebraInvolution.changeCoefficients_tmul, rationalTensorAdelesEquiv_tmul,
      Algebra.TensorProduct.lid_tmul, Algebra.ofId_apply, adeleInclusion_diagonal,
      Algebra.algebraMap_eq_smul_one (A := Adeles E), TensorProduct.smul_tmul, algebraMap_smul]

end Tensor

section Unitary

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The comparison carries the scalar extension of the rational involution to the scalar
extension of the involution over `E`. -/
theorem rationalTensorAdelesEquiv_baseChange (y : Adeles ℚ ⊗[ℚ] A) :
    rationalTensorAdelesEquiv E A (D.rationalInvolution.baseChange (Adeles ℚ) y) =
      D.involution.baseChange (Adeles E) (rationalTensorAdelesEquiv E A y) := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' =>
    rw [AlgebraInvolution.apply_add, map_add, hy, hy', map_add, AlgebraInvolution.apply_add]
  | tmul x a =>
    rw [AlgebraInvolution.baseChange_tmul, rationalTensorAdelesEquiv_tmul,
      rationalTensorAdelesEquiv_tmul, AlgebraInvolution.baseChange_tmul]
    rfl

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The inverse comparison carries the involution over `E` to the rational involution. -/
theorem rationalTensorAdelesEquiv_symm_baseChange (y : Adeles E ⊗[E] A) :
    (rationalTensorAdelesEquiv E A).symm (D.involution.baseChange (Adeles E) y) =
      D.rationalInvolution.baseChange (Adeles ℚ) ((rationalTensorAdelesEquiv E A).symm y) := by
  apply (rationalTensorAdelesEquiv E A).injective
  rw [AlgEquiv.apply_symm_apply, rationalTensorAdelesEquiv_baseChange, AlgEquiv.apply_symm_apply]

/-- **Adelic points of the rational unitary group.** The points of
`G₀ = D.rationalUnitaryGroupScheme` over the adèles of `ℚ` are the unitary units of
`𝔸_E ⊗_E A` for the scalar extension of the involution of `D`. -/
def unitaryAdelicEquiv :
    AdelicGroupPoints ℚ D.rationalUnitaryGroupScheme ≃*
      (D.involution.baseChange (Adeles E)).unitary :=
  (D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ (Adeles ℚ))).trans
    { toFun := fun x => ⟨Units.map (rationalTensorAdelesEquiv E A).toMonoidHom x.val, by
        rw [AlgebraInvolution.mem_unitary_iff]
        change rationalTensorAdelesEquiv E A (x.val : Adeles ℚ ⊗[ℚ] A) *
          D.involution.baseChange (Adeles E)
            (rationalTensorAdelesEquiv E A (x.val : Adeles ℚ ⊗[ℚ] A)) = 1
        rw [← rationalTensorAdelesEquiv_baseChange, ← _root_.map_mul,
          ((D.rationalInvolution.baseChange (Adeles ℚ)).mem_unitary_iff x.val).mp x.property,
          _root_.map_one]⟩
      invFun := fun y => ⟨Units.map (rationalTensorAdelesEquiv E A).symm.toMonoidHom y.val, by
        rw [AlgebraInvolution.mem_unitary_iff]
        change (rationalTensorAdelesEquiv E A).symm (y.val : Adeles E ⊗[E] A) *
          D.rationalInvolution.baseChange (Adeles ℚ)
            ((rationalTensorAdelesEquiv E A).symm (y.val : Adeles E ⊗[E] A)) = 1
        rw [← rationalTensorAdelesEquiv_symm_baseChange, ← _root_.map_mul,
          ((D.involution.baseChange (Adeles E)).mem_unitary_iff y.val).mp y.property,
          _root_.map_one]⟩
      left_inv := fun x => Subtype.ext (Units.ext
        ((rationalTensorAdelesEquiv E A).symm_apply_apply (x.val : Adeles ℚ ⊗[ℚ] A)))
      right_inv := fun y => Subtype.ext (Units.ext
        ((rationalTensorAdelesEquiv E A).apply_symm_apply (y.val : Adeles E ⊗[E] A)))
      map_mul' := fun x y => Subtype.ext (_root_.map_mul _ _ _) }

omit [IsScalarTower E F A] in
/-- The adelic coordinates of a point are the image under `rationalTensorAdelesEquiv` of its
coordinates in `𝔸_ℚ ⊗_ℚ A` (`rationalUnitaryAffinePointsEquiv`). -/
theorem unitaryAdelicEquiv_val (x : AdelicGroupPoints ℚ D.rationalUnitaryGroupScheme) :
    (((unitaryAdelicEquiv D x).val : (Adeles E ⊗[E] A)ˣ) : Adeles E ⊗[E] A) =
      rationalTensorAdelesEquiv E A
        (((D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ (Adeles ℚ)) x).val :
          (Adeles ℚ ⊗[ℚ] A)ˣ) : Adeles ℚ ⊗[ℚ] A) := rfl

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  in
/-- On `ℚ ⊗_ℚ A = A` the scalar extension of the rational involution is the involution. -/
theorem rationalLid_baseChange (y : ℚ ⊗[ℚ] A) :
    Algebra.TensorProduct.lid ℚ A (D.rationalInvolution.baseChange ℚ y) =
      D.involution (Algebra.TensorProduct.lid ℚ A y) := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' =>
    rw [AlgebraInvolution.apply_add, map_add, hy, hy', map_add, AlgebraInvolution.apply_add]
  | tmul r a =>
    rw [AlgebraInvolution.baseChange_tmul, Algebra.TensorProduct.lid_tmul,
      Algebra.TensorProduct.lid_tmul]
    exact (D.rationalInvolution.apply_smul r a).symm

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  in
/-- The inverse identification `A ≃ ℚ ⊗_ℚ A` carries the involution to its scalar extension. -/
theorem rationalLid_symm_involution (a : A) :
    (Algebra.TensorProduct.lid ℚ A).symm (D.involution a) =
      D.rationalInvolution.baseChange ℚ ((Algebra.TensorProduct.lid ℚ A).symm a) := by
  apply (Algebra.TensorProduct.lid ℚ A).injective
  rw [AlgEquiv.apply_symm_apply, rationalLid_baseChange, AlgEquiv.apply_symm_apply]

/-- **Rational points of the rational unitary group** are the unitary units of `A`. -/
def unitaryRationalEquiv :
    RationalGroupPoints ℚ D.rationalUnitaryGroupScheme ≃* D.involution.unitary :=
  (D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ ℚ)).trans
    { toFun := fun x => ⟨Units.map (Algebra.TensorProduct.lid ℚ A).toMonoidHom x.val, by
        rw [AlgebraInvolution.mem_unitary_iff]
        change Algebra.TensorProduct.lid ℚ A (x.val : ℚ ⊗[ℚ] A) *
          D.involution (Algebra.TensorProduct.lid ℚ A (x.val : ℚ ⊗[ℚ] A)) = 1
        rw [← rationalLid_baseChange, ← _root_.map_mul,
          ((D.rationalInvolution.baseChange ℚ).mem_unitary_iff x.val).mp x.property,
          _root_.map_one]⟩
      invFun := fun y => ⟨Units.map (Algebra.TensorProduct.lid ℚ A).symm.toMonoidHom y.val, by
        rw [AlgebraInvolution.mem_unitary_iff]
        change (Algebra.TensorProduct.lid ℚ A).symm (y.val : A) *
          D.rationalInvolution.baseChange ℚ ((Algebra.TensorProduct.lid ℚ A).symm (y.val : A))
            = 1
        rw [← rationalLid_symm_involution, ← _root_.map_mul,
          (D.involution.mem_unitary_iff y.val).mp y.property, _root_.map_one]⟩
      left_inv := fun x => Subtype.ext (Units.ext
        ((Algebra.TensorProduct.lid ℚ A).symm_apply_apply (x.val : ℚ ⊗[ℚ] A)))
      right_inv := fun y => Subtype.ext (Units.ext
        ((Algebra.TensorProduct.lid ℚ A).apply_symm_apply (y.val : A)))
      map_mul' := fun x y => Subtype.ext (_root_.map_mul _ _ _) }

omit [IsScalarTower E F A] in
/-- **Rational points.** The adelic coordinates of the image of a rational point are the
scalar extension `1 ⊗ g` of its rational coordinates `g`. -/
theorem unitaryAdelicEquiv_rational (q : RationalGroupPoints ℚ D.rationalUnitaryGroupScheme) :
    ((unitaryAdelicEquiv D (AdelicGroupPoints.rational ℚ D.rationalUnitaryGroupScheme q)).val :
      (Adeles E ⊗[E] A)ˣ) = baseChangeUnit (Adeles E) ((unitaryRationalEquiv D q).val : Aˣ) := by
  have h : D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ (Adeles ℚ))
      (AdelicGroupPoints.rational ℚ D.rationalUnitaryGroupScheme q) =
        D.rationalInvolution.unitaryMap (Algebra.ofId ℚ (Adeles ℚ))
          (D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ ℚ) q) :=
    D.rationalUnitaryAffinePointsEquiv_naturality _ q
  apply Units.ext
  rw [unitaryAdelicEquiv_val, baseChangeUnit_val, h, AlgebraInvolution.unitaryMap_val]
  exact rationalTensorAdelesEquiv_changeCoefficients E A _

omit [IsScalarTower E F A] in
/-- **The rational subgroup in coordinates.** An adelic point of `G₀` is rational exactly when
its coordinates are `1 ⊗ g` for a unitary unit `g` of `A`. -/
theorem mem_rationalSubgroup_iff_unitaryAdelicEquiv
    (x : AdelicGroupPoints ℚ D.rationalUnitaryGroupScheme) :
    x ∈ AdelicGroupPoints.rationalSubgroup ℚ D.rationalUnitaryGroupScheme ↔
      ∃ g : D.involution.unitary,
        ((unitaryAdelicEquiv D x).val : (Adeles E ⊗[E] A)ˣ) = baseChangeUnit (Adeles E) g.val := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨unitaryRationalEquiv D q, unitaryAdelicEquiv_rational D q⟩
  · rintro ⟨g, hg⟩
    refine ⟨(unitaryRationalEquiv D).symm g, (unitaryAdelicEquiv D).injective (Subtype.ext ?_)⟩
    rw [unitaryAdelicEquiv_rational, MulEquiv.apply_symm_apply, hg]

end Unitary

end Langlands.Shimura.HarrisClozel
