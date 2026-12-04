import Langlands.ClassFieldTheory.Global.QuadraticTensorFixedUnits
import Langlands.Shimura.Unitary.HarrisClozelRegularNormField
import Langlands.Shimura.Unitary.UnitaryTwistedNormBaseChange

/-! # The regular twisted norm fibre on scalar extension -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open NumberField
open scoped TensorProduct

namespace Langlands.Shimura.HarrisClozel

open Langlands.ClassFieldTheory.Global.TensorUnitShapiro
open Langlands.GroupScheme.SU3Root Langlands.GroupScheme.WeilGm
open Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution
open Langlands.Algebra

universe u

variable {E F A : Type u} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (σ.involution.twistedNorm δ))]


local instance : Field (((σ.involution)).normCentralizer δ) := regularNormCentralizerField σ δ hreg.out
local instance : Algebra.IsQuadraticExtension (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) := regularNorm_isQuadraticExtension σ δ

variable (R : Type u) [CommRing R] [Algebra E R]


/-- In the scalar extension of the ordinary norm centralizer the quadratic
tower can be read over the extended fixed field. -/
def regularNormTensorTowerEquiv : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R)) ≃ₐ[E] R ⊗[E] (((σ.involution)).normCentralizer δ) :=
  ((Algebra.TensorProduct.cancelBaseChange E (regularNormFixedField σ δ) (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) R).restrictScalars E).trans
    (Algebra.TensorProduct.comm E (((σ.involution)).normCentralizer δ) R)

@[simp] theorem regularNormTensorTowerEquiv_tmul (x : (((σ.involution)).normCentralizer δ)) (y : (regularNormFixedField σ δ)) (r : R) :
    regularNormTensorTowerEquiv σ δ R (x ⊗ₜ[(regularNormFixedField σ δ)] (y ⊗ₜ[E] r)) =
      r ⊗ₜ[E] (y • x) := rfl

private theorem regularNormTensorTowerEquiv_involution (z : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))) :
    regularNormTensorTowerEquiv σ δ R (quadraticTensorConjugation z) =
      (((σ.involution)).normCentralizerInvolution δ).baseChange R (regularNormTensorTowerEquiv σ δ R z) := by
  have hc := conjugation_unique (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) (regularNormConjugationOverFixedField σ δ)
    (regularNormConjugationOverFixedField_ne_one σ δ)
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul a r =>
      simp only [quadraticTensorConjugation_tmul, regularNormTensorTowerEquiv_tmul,
        baseChange_tmul, ← hc]
      change r ⊗ₜ[E] (a • regularNormConjugationOverFixedField σ δ x) =
        r ⊗ₜ[E] (regularNormConjugationOverFixedField σ δ (a • x))
      rw [map_smul]

private def regularNormTensorUnitsEquiv : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ ≃* (((((σ.involution)).baseChange R)).normCentralizer (baseChangeUnit R δ))ˣ :=
  Units.mapEquiv (((regularNormTensorTowerEquiv σ δ R).toMulEquiv).trans
    (normCentralizerBaseChangeEquiv R (σ.involution) δ).toMulEquiv)

/-- The extended regular norm centralizer units, as units of the scalar-extended
division algebra. -/
def regularNormTensorUnitsVal : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ →* (R ⊗[E] A)ˣ :=
  (((((σ.involution)).baseChange R)).normCentralizerUnitsVal (baseChangeUnit R δ)).comp (regularNormTensorUnitsEquiv σ δ R).toMonoidHom


private theorem regularNormTensorUnitsVal_injective : Function.Injective (regularNormTensorUnitsVal σ δ R) :=
  (((((σ.involution)).baseChange R)).normCentralizerUnitsVal_injective (baseChangeUnit R δ)).comp
    (regularNormTensorUnitsEquiv σ δ R).injective

theorem regularNormTensorUnitsVal_commute (x : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ) : Commute ((regularNormTensorUnitsVal σ δ R) x) (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ)) :=
  Commute.units_of_val ((((((σ.involution)).baseChange R)).mem_normCentralizer_iff (baseChangeUnit R δ) _).mp
    ((regularNormTensorUnitsEquiv σ δ R x).val).property)

private theorem exists_regularNormTensorUnitsVal (x : (R ⊗[E] A)ˣ) (hx : Commute x (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))) :
    ∃ z : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ, (regularNormTensorUnitsVal σ δ R) z = x := by
  let e := regularNormTensorUnitsEquiv σ δ R
  refine ⟨e.symm (((((σ.involution)).baseChange R)).normCentralizerUnitsOfCommute (baseChangeUnit R δ) x hx), ?_⟩
  change ((((σ.involution)).baseChange R)).normCentralizerUnitsVal (baseChangeUnit R δ) (e (e.symm (((((σ.involution)).baseChange R)).normCentralizerUnitsOfCommute (baseChangeUnit R δ) x hx))) = x
  rw [e.apply_symm_apply, ((((σ.involution)).baseChange R)).normCentralizerUnitsVal_ofCommute]

private theorem regularNormTensor_mul_comm (a b : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))) : a * b = b * a :=
  @mul_comm _ (Algebra.TensorProduct.instCommSemiring (R := (regularNormFixedField σ δ)) (A := (((σ.involution)).normCentralizer δ)) (B := ((regularNormFixedField σ δ) ⊗[E] R))).toCommMagma
    a b

private theorem regularNormTensorUnits_mul_comm (x y : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ) : x * y = y * x :=
  Units.ext (regularNormTensor_mul_comm σ δ R x.val y.val)

private theorem regularNormTensorUnits_commute (x y : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ) : Commute x y :=
  regularNormTensorUnits_mul_comm σ δ R x y

private theorem units_commute_of_commute_regularNorm (x y : (R ⊗[E] A)ˣ)
    (hx : Commute x (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))) (hy : Commute y (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))) : Commute x y := by
  obtain ⟨x', rfl⟩ := exists_regularNormTensorUnitsVal σ δ R x hx
  obtain ⟨y', rfl⟩ := exists_regularNormTensorUnitsVal σ δ R y hy
  exact (regularNormTensorUnits_commute σ δ R x' y').map (regularNormTensorUnitsVal σ δ R)

private theorem regularNormTensorUnitsVal_conjugation (x : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ) :
    (regularNormTensorUnitsVal σ δ R) (quadraticTensorUnitConjugation x) = (baseChangeUnit R δ) * ((((σ.involution)).baseChange R)).units ((regularNormTensorUnitsVal σ δ R) x) * (baseChangeUnit R δ)⁻¹ := by
  apply Units.ext
  let e := regularNormTensorTowerEquiv σ δ R
  let g := normCentralizerBaseChangeEquiv R (σ.involution) δ
  change (g (e (quadraticTensorConjugation x.val))).val =
    ((((σ.involution)).baseChange R)).twistLinear (baseChangeUnit R δ) (g (e x.val)).val
  rw [regularNormTensorTowerEquiv_involution, normCentralizerBaseChangeEquiv_involution]
  rfl

/-- The fixed-field unit after extension of scalars, read in the ambient unit group. -/
def regularNormBaseChangeFixedUnitsVal : ((regularNormFixedField σ δ) ⊗[E] R)ˣ →* (R ⊗[E] A)ˣ :=
  ((regularNormTensorUnitsVal σ δ R)).comp scalarTensorUnit


theorem regularNormBaseChangeFixedUnitsVal_eq_map (k : ((regularNormFixedField σ δ) ⊗[E] R)ˣ) :
    (regularNormBaseChangeFixedUnitsVal σ δ R) k =
      Units.map
        (Algebra.TensorProduct.map (AlgHom.id E R) (((((σ.involution)).normCentralizer δ)).val.comp ((regularNormFixedField σ δ)).val)).toMonoidHom
        (Units.mapEquiv (Algebra.TensorProduct.comm E (regularNormFixedField σ δ) R).toMulEquiv k) := by
  apply Units.ext
  let e := regularNormTensorTowerEquiv σ δ R
  let g := normCentralizerBaseChangeEquiv R (σ.involution) δ
  change (g (e ((1 : (((σ.involution)).normCentralizer δ)) ⊗ₜ[(regularNormFixedField σ δ)] (k : ((regularNormFixedField σ δ) ⊗[E] R))))).val =
    Algebra.TensorProduct.map (AlgHom.id E R) (((((σ.involution)).normCentralizer δ)).val.comp ((regularNormFixedField σ δ)).val)
      ((Algebra.TensorProduct.comm E (regularNormFixedField σ δ) R) (k : ((regularNormFixedField σ δ) ⊗[E] R)))
  generalize (k : ((regularNormFixedField σ δ) ⊗[E] R)) = z
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ =>
    simp only [TensorProduct.tmul_add, map_add, Subalgebra.coe_add, h₁, h₂]
  | tmul a r =>
    rw [regularNormTensorTowerEquiv_tmul, Algebra.smul_def, mul_one,
      normCentralizerBaseChangeEquiv_val, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl


/-- Extending a fixed-field unit agrees with extending its ambient unit. -/
theorem regularNormBaseChangeFixedUnitsVal_principal (k : (regularNormFixedField σ δ)ˣ) :
    (regularNormBaseChangeFixedUnitsVal σ δ R) ((Units.map (Algebra.TensorProduct.includeLeft : (regularNormFixedField σ δ) →ₐ[E] ((regularNormFixedField σ δ) ⊗[E] R)).toMonoidHom) k) = baseChangeUnit R (regularNormFixedUnitsVal σ δ k) := by
  apply Units.ext
  let e := regularNormTensorTowerEquiv σ δ R
  let g := normCentralizerBaseChangeEquiv R (σ.involution) δ
  change (g (e ((1 : (((σ.involution)).normCentralizer δ)) ⊗ₜ[(regularNormFixedField σ δ)] (k.val ⊗ₜ[E] (1 : R))))).val =
    (1 : R) ⊗ₜ[E] (algebraMap (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) k.val).val
  rw [regularNormTensorTowerEquiv_tmul, Algebra.smul_def, mul_one,
    normCentralizerBaseChangeEquiv_val, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

private theorem regularNormBaseChangeFixedUnitsVal_injective : Function.Injective (regularNormBaseChangeFixedUnitsVal σ δ R) :=
  (regularNormTensorUnitsVal_injective σ δ R).comp
    (scalarTensorUnit_injective (K := (regularNormFixedField σ δ)) (L := (((σ.involution)).normCentralizer δ)) (R := ((regularNormFixedField σ δ) ⊗[E] R)))

private theorem regularNormBaseChangeFixedUnitsVal_twistLinear (k : ((regularNormFixedField σ δ) ⊗[E] R)ˣ) :
    ((((σ.involution)).baseChange R)).twistLinear (baseChangeUnit R δ) ((regularNormBaseChangeFixedUnitsVal σ δ R) k).val = ((regularNormBaseChangeFixedUnitsVal σ δ R) k).val := by
  let x : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ := scalarTensorUnit k
  have hx : quadraticTensorUnitConjugation x = x := by
    apply Units.ext
    apply (quadraticTensorConjugation_eq_self_iff x.val).mpr
    exact ⟨k.val, rfl⟩
  have h := regularNormTensorUnitsVal_conjugation σ δ R x
  rw [hx] at h
  exact congrArg Units.val h.symm

private theorem regularNormBaseChangeFixedUnitsVal_norm (x : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ) :
    (regularNormBaseChangeFixedUnitsVal σ δ R) ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] R)) x) = (baseChangeUnit R δ) * ((((σ.involution)).baseChange R)).units ((regularNormTensorUnitsVal σ δ R) x) * (baseChangeUnit R δ)⁻¹ * (regularNormTensorUnitsVal σ δ R) x := by
  change (regularNormTensorUnitsVal σ δ R) (scalarTensorUnit ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] R)) x)) = _
  rw [scalarTensorUnit_tensorNormUnits_quadratic, regularNormTensorUnits_mul_comm σ δ R x,
    _root_.map_mul,
    regularNormTensorUnitsVal_conjugation]

theorem regularNormBaseChange_mem_unitary (ha : ((σ.involution)).twistedNorm δ ∈ ((σ.involution)).unitary) :
    (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ)) ∈ ((((σ.involution)).baseChange R)).unitary := by
  rw [((((σ.involution)).baseChange R)).mem_unitary_iff, twistedNorm_baseChange, baseChangeUnit_val, baseChange_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, (((σ.involution)).mem_unitary_iff _).mp ha]
  rfl

/-- For a unitary norm, the quadratic norm of a centralizer unit is its Gram value. -/
theorem regularNormBaseChangeFixedUnitsVal_norm_of_unitary
    (ha : ((σ.involution)).twistedNorm δ ∈ ((σ.involution)).unitary) (x : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ) :
    (regularNormBaseChangeFixedUnitsVal σ δ R) ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] R)) x) = (regularNormTensorUnitsVal σ δ R) x * ((((σ.involution)).baseChange R)).units ((regularNormTensorUnitsVal σ δ R) x) := by
  have haR := regularNormBaseChange_mem_unitary σ δ R ha
  have hx := regularNormTensorUnitsVal_commute σ δ R x
  have hy := ((((σ.involution)).baseChange R)).units_commute_of_commute_unitary haR hx
  have hC := units_commute_of_commute_regularNorm σ δ R
  have ht := ((((σ.involution)).baseChange R)).twistLinear_eq_apply_of_norm_mem_unitary (baseChangeUnit R δ) hC haR ((regularNormTensorUnitsVal σ δ R) x) hx
  have ht' : (baseChangeUnit R δ) * ((((σ.involution)).baseChange R)).units ((regularNormTensorUnitsVal σ δ R) x) * (baseChangeUnit R δ)⁻¹ = ((((σ.involution)).baseChange R)).units ((regularNormTensorUnitsVal σ δ R) x) := Units.ext ht
  rw [regularNormBaseChangeFixedUnitsVal_norm, ht', (hC _ _ hy hx).eq]

theorem regularNormTensorUnitsVal_commute_fixedUnit (x : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] R))ˣ) (k : ((regularNormFixedField σ δ) ⊗[E] R)ˣ) :
    Commute ((regularNormTensorUnitsVal σ δ R) x) ((regularNormBaseChangeFixedUnitsVal σ δ R) k) :=
  (regularNormTensorUnits_commute σ δ R x (scalarTensorUnit k)).map (regularNormTensorUnitsVal σ δ R)

/-- A unit fixed by the involution twisted by `δ` comes from the scalar
extension of the fixed field. -/
theorem exists_regularNormBaseChangeFixedUnitsVal (b : (R ⊗[E] A)ˣ)
    (hfix : ((((σ.involution)).baseChange R)).twistLinear (baseChangeUnit R δ) b.val = b.val) : ∃ k : ((regularNormFixedField σ δ) ⊗[E] R)ˣ, (regularNormBaseChangeFixedUnitsVal σ δ R) k = b := by
  have hc : Commute b (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ)) :=
    Commute.units_of_val (((((σ.involution)).baseChange R)).commute_twistedNorm_of_twistLinear_eq (baseChangeUnit R δ) b.val hfix)
  obtain ⟨x, hx⟩ := exists_regularNormTensorUnitsVal σ δ R b hc
  have hxf : quadraticTensorUnitConjugation x = x := by
    apply regularNormTensorUnitsVal_injective σ δ R
    rw [regularNormTensorUnitsVal_conjugation, hx]
    exact Units.ext hfix
  obtain ⟨k, hk, -⟩ := existsUnique_scalarTensorUnit_of_fixed x hxf
  exact ⟨k, (congrArg ((regularNormTensorUnitsVal σ δ R)) hk).trans hx⟩

/-- For a unitary norm, an involution-fixed unit in its centralizer descends
to the extended fixed field. -/
theorem exists_regularNormBaseChangeFixedUnitsVal_of_unitary
    (ha : ((σ.involution)).twistedNorm δ ∈ ((σ.involution)).unitary) (b : (R ⊗[E] A)ˣ)
    (hc : Commute b (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))) (hb : ((((σ.involution)).baseChange R)).units b = b) : ∃ k : ((regularNormFixedField σ δ) ⊗[E] R)ˣ, (regularNormBaseChangeFixedUnitsVal σ δ R) k = b := by
  apply exists_regularNormBaseChangeFixedUnitsVal σ δ R b
  rw [((((σ.involution)).baseChange R)).twistLinear_eq_apply_of_norm_mem_unitary (baseChangeUnit R δ)
    (units_commute_of_commute_regularNorm σ δ R)
    (regularNormBaseChange_mem_unitary σ δ R ha) b hc]
  exact congrArg Units.val hb

private theorem twistedNorm_fixedScalar_mul (k : ((regularNormFixedField σ δ) ⊗[E] R)ˣ) : ((((σ.involution)).baseChange R)).twistedNorm ((regularNormBaseChangeFixedUnitsVal σ δ R) k * (baseChangeUnit R δ)) = (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ)) :=
  (((((σ.involution)).baseChange R)).twistedNorm_mul_left_eq_iff (baseChangeUnit R δ) ((regularNormBaseChangeFixedUnitsVal σ δ R) k)).mpr
    (regularNormBaseChangeFixedUnitsVal_twistLinear σ δ R k)

/-- Every element in the extended norm fibre is uniquely the original extended
element multiplied by a fixed-field unit of the extended scalars. -/
def regularNormBaseChangeFibreEquiv : ((regularNormFixedField σ δ) ⊗[E] R)ˣ ≃ {γ : (R ⊗[E] A)ˣ // ((((σ.involution)).baseChange R)).twistedNorm γ = (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))} := by
  let e (k : ((regularNormFixedField σ δ) ⊗[E] R)ˣ) : {γ : (R ⊗[E] A)ˣ // ((((σ.involution)).baseChange R)).twistedNorm γ = (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))} :=
    ⟨(regularNormBaseChangeFixedUnitsVal σ δ R) k * (baseChangeUnit R δ), twistedNorm_fixedScalar_mul σ δ R k⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro k l he
    exact regularNormBaseChangeFixedUnitsVal_injective σ δ R
      (mul_right_cancel (congrArg Subtype.val he))
  · intro γ
    let b := γ.val * (baseChangeUnit R δ)⁻¹
    have hb : b * (baseChangeUnit R δ) = γ.val := by simp [b, mul_assoc]
    have hfix : ((((σ.involution)).baseChange R)).twistLinear (baseChangeUnit R δ) b.val = b.val := by
      apply (((((σ.involution)).baseChange R)).twistedNorm_mul_left_eq_iff (baseChangeUnit R δ) b).mp
      rw [hb]
      exact γ.2
    obtain ⟨k, hk⟩ := exists_regularNormBaseChangeFixedUnitsVal σ δ R b hfix
    refine ⟨k, Subtype.ext ?_⟩
    change (regularNormBaseChangeFixedUnitsVal σ δ R) k * (baseChangeUnit R δ) = γ.val
    rw [hk, hb]

@[simp] theorem regularNormBaseChangeFibreEquiv_apply (k : ((regularNormFixedField σ δ) ⊗[E] R)ˣ) :
    (regularNormBaseChangeFibreEquiv σ δ R k).val = (regularNormBaseChangeFixedUnitsVal σ δ R) k * (baseChangeUnit R δ) := rfl

/-- The extended regular norm fibre has one common embedded twisted
centralizer subgroup. -/
theorem twistedCentralizer_eq_of_sameRegularNorm_baseChange (γ : (R ⊗[E] A)ˣ)
    (hγ : ((((σ.involution)).baseChange R)).twistedNorm γ = (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))) :
    twistedCentralizer ((((σ.involution)).baseChange R)).inverseUnits γ = twistedCentralizer ((((σ.involution)).baseChange R)).inverseUnits (baseChangeUnit R δ) := by
  obtain ⟨k, hk⟩ := (regularNormBaseChangeFibreEquiv σ δ R).surjective ⟨γ, hγ⟩
  have he : (regularNormBaseChangeFixedUnitsVal σ δ R) k * (baseChangeUnit R δ) = γ := congrArg Subtype.val hk
  rw [← he]
  exact ((((σ.involution)).baseChange R)).twistedCentralizer_mul_left_eq_of_fixed (baseChangeUnit R δ)
    (units_commute_of_commute_regularNorm σ δ R) ((regularNormBaseChangeFixedUnitsVal σ δ R) k)
    (regularNormBaseChangeFixedUnitsVal_twistLinear σ δ R k)

/-- For a regular norm lying in the unitary group, the centralizers on the
ordinary and twisted sides coincide as subgroups after scalar extension. -/
theorem twistedCentralizer_eq_unitaryCentralizer_regularNorm_baseChange
    (ha : ((σ.involution)).twistedNorm δ ∈ ((σ.involution)).unitary) (γ : (R ⊗[E] A)ˣ) (hγ : ((((σ.involution)).baseChange R)).twistedNorm γ = (((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))) :
    twistedCentralizer ((((σ.involution)).baseChange R)).inverseUnits γ = ((((σ.involution)).baseChange R)).unitary ⊓ Subgroup.centralizer {(((((σ.involution)).baseChange R)).twistedNorm (baseChangeUnit R δ))} := by
  rw [twistedCentralizer_eq_of_sameRegularNorm_baseChange σ δ R γ hγ]
  exact ((((σ.involution)).baseChange R)).twistedCentralizer_eq_unitaryCentralizer_of_norm_mem_unitary (baseChangeUnit R δ)
    (units_commute_of_commute_regularNorm σ δ R)
    (regularNormBaseChange_mem_unitary σ δ R ha)

/-- Twisted conjugacy in the extended regular norm fibre is equality modulo
the determinant norm on the extended quadratic tensor algebra. -/
theorem isTwistedConjugate_regularNormBaseChangeFibre_iff (k l : ((regularNormFixedField σ δ) ⊗[E] R)ˣ) :
    IsTwistedConjugate ⊤ ((((σ.involution)).baseChange R)).inverseUnits ((regularNormBaseChangeFixedUnitsVal σ δ R) k * (baseChangeUnit R δ)) ((regularNormBaseChangeFixedUnitsVal σ δ R) l * (baseChangeUnit R δ)) ↔ k / l ∈ ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] R))).range := by
  have hquot : ((regularNormBaseChangeFixedUnitsVal σ δ R) k)⁻¹ * (regularNormBaseChangeFixedUnitsVal σ δ R) l = (regularNormBaseChangeFixedUnitsVal σ δ R) (l / k) := by
    rw [div_eq_mul_inv, mul_comm l, _root_.map_mul, map_inv]
  rw [((((σ.involution)).baseChange R)).isTwistedConjugate_fixedUnit_mul_iff (baseChangeUnit R δ)
    (units_commute_of_commute_regularNorm σ δ R) ((regularNormBaseChangeFixedUnitsVal σ δ R) k) ((regularNormBaseChangeFixedUnitsVal σ δ R) l)
    (regularNormBaseChangeFixedUnitsVal_twistLinear σ δ R k)
    (regularNormBaseChangeFixedUnitsVal_twistLinear σ δ R l), hquot]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨z, rfl⟩ := exists_regularNormTensorUnitsVal σ δ R x hx
    have hz := regularNormBaseChangeFixedUnitsVal_norm σ δ R z
    have h : (regularNormBaseChangeFixedUnitsVal σ δ R) (l / k) = ((regularNormBaseChangeFixedUnitsVal σ δ R) ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] R)) z))⁻¹ := he.trans (congrArg Inv.inv hz.symm)
    have hkl : l / k = ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] R)) z)⁻¹ := regularNormBaseChangeFixedUnitsVal_injective σ δ R
      (by rw [map_inv]; exact h)
    exact ⟨z, by simpa only [inv_div, inv_inv] using (congrArg Inv.inv hkl).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨(regularNormTensorUnitsVal σ δ R) z, regularNormTensorUnitsVal_commute σ δ R z, ?_⟩
    rw [← regularNormBaseChangeFixedUnitsVal_norm, hz, ← map_inv, inv_div]

end Langlands.Shimura.HarrisClozel
