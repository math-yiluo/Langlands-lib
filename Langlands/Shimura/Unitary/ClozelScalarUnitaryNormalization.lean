import Langlands.Shimura.Unitary.ClozelUnitaryScalarSigns
import Langlands.Global.RationalIdeleSignExtension
import Mathlib.Analysis.Real.Sqrt

/-! # Unitary normalization of Clozel's scalar character -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "ν" => character ℚ G D.rationalMultiplier
local notation "Bₐ" => CommAlgCat.of ℚ (Adeles ℚ)

private def complexOfPositiveUnit : ℝ≥0ˣ →ₜ* ℂˣ :=
  RationalIdeleSign.complexOfRealUnit.comp ⟨Units.map NNReal.toRealHom.toMonoidHom,
    NNReal.continuous_coe.units_map _⟩

private def complexUnitNNNorm : ℂˣ →ₜ* ℝ≥0ˣ :=
  ⟨Units.map (nnnormHom : ℂ →*₀ ℝ≥0).toMonoidHom, continuous_nnnorm.units_map _⟩

private def absOfComplexUnit : ℂˣ →ₜ* ℂˣ :=
  complexOfPositiveUnit.comp complexUnitNNNorm

private theorem absOfComplexUnit_val (z : ℂˣ) :
    (absOfComplexUnit z : ℂ) = ((‖(z : ℂ)‖ : ℝ) : ℂ) := rfl

/-- The unitary part of a scalar Hecke character, pulled back to the actual scalar points. -/
def clozelUnitaryScalarCharacterOnPoints (χ : HeckeCharacter ℚ) : AdelicGroupPoints ℚ S₀ →ₜ* ℂˣ :=
  let ψ := clozelScalarHeckeCharacterOnPoints χ
  ψ / (absOfComplexUnit.comp ψ)

theorem norm_clozelUnitaryScalarCharacterOnPoints (χ : HeckeCharacter ℚ)
    (s : AdelicGroupPoints ℚ S₀) :
    ‖(clozelUnitaryScalarCharacterOnPoints χ s : ℂ)‖ = 1 := by
  let z := clozelScalarHeckeCharacterOnPoints χ s
  change ‖((z / absOfComplexUnit z : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_div_eq_div_val, norm_div, absOfComplexUnit_val,
    Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z.ne_zero)]

theorem clozelUnitaryScalarCharacterOnPoints_eq_of_norm_one (χ : HeckeCharacter ℚ)
    (s : AdelicGroupPoints ℚ S₀) (h : ‖(clozelScalarHeckeCharacterOnPoints χ s : ℂ)‖ = 1) :
    clozelUnitaryScalarCharacterOnPoints χ s = clozelScalarHeckeCharacterOnPoints χ s := by
  let z := clozelScalarHeckeCharacterOnPoints χ s
  change z / absOfComplexUnit z = z
  have he : absOfComplexUnit z = 1 := Units.ext (by rw [absOfComplexUnit_val, h]; norm_num)
  rw [he, div_one]

@[simp] theorem clozelUnitaryScalarCharacterOnPoints_rational (χ : HeckeCharacter ℚ)
    (s : RationalGroupPoints ℚ S₀) :
    clozelUnitaryScalarCharacterOnPoints χ (rational ℚ S₀ s) = 1 := by
  rw [clozelUnitaryScalarCharacterOnPoints_eq_of_norm_one]
  · exact clozelScalarHeckeCharacterOnPoints_rational χ s
  · simp only [clozelScalarHeckeCharacterOnPoints_rational, Units.val_one, norm_one]

private theorem scalarAdelicEquiv_eq_characterValue_id (s : AdelicGroupPoints ℚ S₀) :
    Lie.characterValue (𝟙 (Gm (Spec R))) s = clozelScalarAdelicEquiv s := by
  change Gm.affineUnitsEquiv R Bₐ (s ≫ 𝟙 _) = _
  rw [Category.comp_id]
  rfl

/-- The unitary normalization of a character with real component `t ↦ t^e`
is trivial on the positive real points of the scalar torus. -/
theorem clozelUnitaryScalarCharacterOnPoints_of_mem_intrinsicSubgroup
    (e : ℕ) (χ : HeckeCharacter ℚ)
    (hχ : ∀ t : ℝˣ, χ.onIdeles (RationalIdeleSign.realInclusion t) =
      RationalIdeleSign.complexOfRealUnit t ^ e)
    {s : AdelicGroupPoints ℚ S₀}
    (hs : s ∈ PositiveRealTorus.intrinsicSubgroup ℚ (Gm (Spec R))) :
    clozelUnitaryScalarCharacterOnPoints χ s = 1 := by
  obtain ⟨a, ha⟩ :=
    (PositiveRealTorus.mem_intrinsicSubgroup_iff ℚ _ s).mp hs (𝟙 (Gm (Spec R)))
  rw [scalarAdelicEquiv_eq_characterValue_id] at ha
  let t : ℝˣ := Units.map NNReal.toRealHom.toMonoidHom a
  have ht : RationalIdeleSign.realInclusion t = PositiveRealIdeles.full ℚ a :=
    Units.ext rfl
  let z := clozelScalarHeckeCharacterOnPoints χ s
  have hz : z = RationalIdeleSign.complexOfRealUnit t ^ e := by
    change χ.onIdeles (clozelScalarAdelicEquiv s) = _
    rw [← ha, ← ht, hχ]
  change z / absOfComplexUnit z = 1
  apply div_eq_one.mpr
  apply Units.ext
  rw [absOfComplexUnit_val, hz, Units.val_pow_eq_pow_val]
  change (((a : ℝ≥0) : ℝ) : ℂ) ^ e = ((‖(((a : ℝ≥0) : ℝ) : ℂ) ^ e‖ : ℝ) : ℂ)
  rw [← Complex.ofReal_pow, Complex.norm_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) _)]

private def sqrtPositiveUnit : ℝ≥0ˣ →ₜ* ℝ≥0ˣ :=
  ⟨Units.map NNReal.sqrtHom.toMonoidHom, NNReal.continuous_sqrt.units_map _⟩

private theorem sqrtPositiveUnit_sq (a : ℝ≥0ˣ) : sqrtPositiveUnit a ^ 2 = a :=
  Units.ext (NNReal.sq_sqrt a.val)

private theorem sqrtPositiveUnit_pow_two (a : ℝ≥0ˣ) : sqrtPositiveUnit (a ^ 2) = a := by
  rw [map_pow, sqrtPositiveUnit_sq]

/-- The positive norm twist by `|ν|^(e/2)`, where `ν` is the actual similitude multiplier. -/
def clozelMultiplierNormTwist (e : ℕ) : AdelicGroupPoints ℚ G →ₜ* ℂˣ :=
  (complexOfPositiveUnit.comp (sqrtPositiveUnit.comp ((IdeleAbsoluteValue.full ℚ).comp ν))) ^ e

@[simp] theorem clozelMultiplierNormTwist_rational (e : ℕ) (g : RationalGroupPoints ℚ G) :
    D.clozelMultiplierNormTwist e (rational ℚ G g) = 1 := by
  rw [clozelMultiplierNormTwist, ContinuousMonoidHom.pow_apply]
  change complexOfPositiveUnit (sqrtPositiveUnit (IdeleAbsoluteValue.full ℚ (ν (rational ℚ G g)))) ^
      e = 1
  rw [character_rational, IdeleAbsoluteValue.full_diagonalUnits, map_one, map_one, one_pow]

@[simp] theorem clozelMultiplierNormTwist_unitary (e : ℕ) (u : AdelicGroupPoints ℚ U) :
    D.clozelMultiplierNormTwist e (unitary u) = 1 := by
  let T := (algSpec R).obj (op Bₐ)
  let k := GroupScheme.kernelPointsEquiv D.rationalMultiplier T
  have h : ν (unitary u) = 1 := by
    change Gm.affineUnitsEquiv R Bₐ (((k u).val) ≫ D.rationalMultiplier.hom.hom) = 1
    rw [show (k u).val ≫ D.rationalMultiplier.hom.hom = 1 from (k u).property, map_one]
  rw [clozelMultiplierNormTwist, ContinuousMonoidHom.pow_apply]
  change complexOfPositiveUnit (sqrtPositiveUnit (IdeleAbsoluteValue.full ℚ (ν (unitary u)))) ^
      e = 1
  rw [h, map_one, map_one, map_one, one_pow]

/-- On scalar points the norm twist restores the norm of the parity-normalized character. -/
theorem clozelUnitaryScalarCharacterOnPoints_mul_normTwist (e : ℕ) (χ : HeckeCharacter ℚ)
    (hχ : ∀ x : Ideles ℚ, ‖(χ.onIdeles x : ℂ)‖ =
      ((IdeleAbsoluteValue.full ℚ x : NNReal) : ℝ) ^ e)
    (s : AdelicGroupPoints ℚ S₀) :
    clozelUnitaryScalarCharacterOnPoints χ s * D.clozelMultiplierNormTwist e (scalar s) =
      clozelScalarHeckeCharacterOnPoints χ s := by
  let x := clozelScalarAdelicEquiv s
  let z := clozelScalarHeckeCharacterOnPoints χ s
  have hscalar : ν (scalar s) = x ^ 2 := by
    change Gm.affineUnitsEquiv R Bₐ
      (GroupScheme.affinePointsTarget G D.rationalMultiplier Bₐ
        (GroupScheme.affinePointsTarget S₀ S Bₐ s)) = (Gm.affineUnitsEquiv R Bₐ s) ^ 2
    rw [D.multiplier_scalarPoint Bₐ s, map_pow]
  have htwist : D.clozelMultiplierNormTwist e (scalar s) = absOfComplexUnit z := by
    rw [clozelMultiplierNormTwist, ContinuousMonoidHom.pow_apply]
    change complexOfPositiveUnit (sqrtPositiveUnit (IdeleAbsoluteValue.full ℚ (ν (scalar s)))) ^
        e = absOfComplexUnit z
    rw [hscalar, map_pow (IdeleAbsoluteValue.full ℚ), sqrtPositiveUnit_pow_two, ← map_pow]
    apply Units.ext
    change (((((IdeleAbsoluteValue.full ℚ x) ^ e : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) =
      (absOfComplexUnit z : ℂ)
    rw [absOfComplexUnit_val, show (z : ℂ) = (χ.onIdeles x : ℂ) from rfl, hχ] <;> rfl
  change z / absOfComplexUnit z * D.clozelMultiplierNormTwist e (scalar s) = z
  rw [htwist, div_mul_cancel]

end Langlands.Shimura.CentralSimpleUnitaryData
