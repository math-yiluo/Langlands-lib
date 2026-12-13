import Langlands.Shimura.Unitary.HarrisClozelSignaturePlaceChart
import Langlands.Shimura.Unitary.Reflex

/-! # Real components under restriction to the rational places -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicWeilRestriction

private theorem rationalComponent (p : NumberField.InfinitePlace ℚ)
    (b : p.Completion →+* ℂ) (hb : Continuous b) (x : Adeles ℚ) :
    b (x.1 p) = (realRatCompletion.symm (x.1 Rat.infinitePlace) : ℂ) := by
  have h : p = Rat.infinitePlace := Subsingleton.elim _ _
  subst p
  have he : b.comp realRatCompletion.toRingEquiv.toRingHom = Complex.ofRealHom :=
    Complex.ringHom_eq_ofReal_of_continuous (hb.comp continuous_realRatCompletion)
  have he' := DFunLike.congr_fun he (realRatCompletion.symm (x.1 Rat.infinitePlace))
  change b (realRatCompletion _) = _ at he'
  rwa [AlgEquiv.apply_symm_apply] at he'

variable {E F : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  {Φ : (E →+* ℝ) → (F →+* ℂ)}

/-- The selected complex places, enumerated by the real embeddings. -/
def signaturePlaces (hΦ : IsCMSection E F Φ) : (E →+* ℝ) ≃ NumberField.InfinitePlace F where
  toFun τ := NumberField.InfinitePlace.mk (Φ τ)
  invFun v := realPlaceBelow E v.embedding
  left_inv τ := by
    change realPlaceBelow E (NumberField.InfinitePlace.mk (Φ τ)).embedding = τ
    have h := (NumberField.InfinitePlace.mk (Φ τ)).mk_embedding
    rcases NumberField.InfinitePlace.mk_eq_iff.mp h with h | h
    · rw [h, realPlaceBelow_of_isCMSection E hΦ]
    · rw [← realPlaceBelow_conjugate, h, realPlaceBelow_of_isCMSection E hΦ]
  right_inv v := by
    have h := (comp_realPlaceBelow E v.embedding).trans (hΦ _).symm
    rcases eq_or_eq_conjugate_of_comp_eq _ _ h with h | h
    · exact (congrArg NumberField.InfinitePlace.mk h.symm).trans v.mk_embedding
    · exact (NumberField.InfinitePlace.mk_conjugate_eq _).symm.trans
        ((congrArg NumberField.InfinitePlace.mk h.symm).trans v.mk_embedding)

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {A : Type} [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (τ : E →+* ℝ)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "vτ" => NumberField.InfinitePlace.mk (Φ τ)
local notation "∞Q" => Sum.inl Rat.infinitePlace
local notation "rcoord" =>
  FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))

omit [IsTotallyReal E] [Algebra.IsQuadraticExtension E F] [Algebra E (Adeles F)]
  [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)] in
private theorem realComponent (φ : F →+* ℂ) (x : Adeles ℚ) :
    letI : Algebra F ℂ := φ.toAlgebra
    (complexCompletionChart φ).val (adeleProjection F (.inl (NumberField.InfinitePlace.mk φ))
      (adeleInclusion (K := E) (adeleInclusion x))) =
        (realRatCompletion.symm (adeleProjection ℚ ∞Q x) : ℂ) := by
  let _ : Algebra F ℂ := φ.toAlgebra
  let v := NumberField.InfinitePlace.mk φ
  let u := v.comap (algebraMap E F)
  let a := complexCompletionChart φ
  exact rationalComponent (u.comap (algebraMap ℚ E))
    (a.val.toRingEquiv.toRingHom.comp ((infiniteCompletionMap (algebraMap E F) v).comp
      (infiniteCompletionMap (algebraMap ℚ E) u)))
    (a.property.1.comp ((continuous_infiniteCompletionMap (algebraMap E F) v).comp
      (continuous_infiniteCompletionMap (algebraMap ℚ E) u))) x

omit [Algebra.IsCentral F A] [IsScalarTower ℚ F A] in
private theorem realTensorComponent (z : Adeles ℚ ⊗[ℚ] A) :
    letI : Algebra E ℝ := τ.toAlgebra
    letI : Algebra F ℂ := (Φ τ).toAlgebra
    let a := complexCompletionChart (Φ τ)
    let u := FiniteUnitary.matrixChartOfCenterCompatible D.dimension
      (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ)
    u.val (changeCoefficients a.val.toAlgHom (changeCoefficients (adeleProjection F (.inl vτ))
      (divisionTensorAdelesEquiv E F A (rationalTensorAdelesEquiv E A z)))) =
      C.realMatrixEquiv D.totallyRealBasis (changeCoefficients realRatCompletion.symm.toAlgHom
        (changeCoefficients (adeleProjection ℚ ∞Q) z)) τ := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Algebra F ℂ := (Φ τ).toAlgebra
  intro a u
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [_root_.map_add, Pi.add_apply, hz, ht]
  | tmul x b =>
    rw [rationalTensorAdelesEquiv_tmul, divisionTensorAdelesEquiv_tmul,
      changeCoefficients_tmul, changeCoefficients_tmul, changeCoefficients_tmul,
      changeCoefficients_tmul, HarrisSignatureCharts.realMatrixEquiv_tmul]
    simp only [AlgEquiv.coe_toAlgHom, a, realComponent]
    rw [← mul_one (realRatCompletion.symm _ : ℂ), ← smul_eq_mul,
      ← TensorProduct.smul_tmul', map_smul, u.property]
    conv_rhs =>
      rw [← mul_one (realRatCompletion.symm _), ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
    simp

/-- The chart over the real embedding agrees on every adelic point with the
signature chart on the corresponding CM completion. -/
theorem realFactorsEquiv_atPlace (x : AdelicGroupPoints F Gd) :
    realFactorsEquiv D C (atPlace ℚ GQ ∞Q (divisionRationalAdelicEquiv D x)) τ =
      signaturePlaceChart D C τ (atPlace F Gd (.inl vτ) x) := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Algebra F ℂ := (Φ τ).toAlgebra
  let a := complexCompletionChart (Φ τ)
  let u := FiniteUnitary.matrixChartOfCenterCompatible D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ)
  apply Units.ext
  funext i
  cases i
  rw [realFactorsEquiv_val, realFactorsAlgEquiv_apply, affinePointsEquiv_atPlace]
  refine (realTensorComponent D C τ (rcoord (divisionRationalAdelicEquiv D x)).val).symm.trans ?_
  change u.val (changeCoefficients a.val.toAlgHom (changeCoefficients (adeleProjection F (.inl vτ))
    (divisionTensorAdelesEquiv E F A (divisionRationalAdelicUnits (F := F)
      (rcoord (divisionRationalAdelicEquiv D x))).val))) =
    u.val (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F ℂ)
      ((Gd).affinePointMap (CommAlgCat.ofHom a.val.toAlgHom)
        (atPlace F Gd (.inl vτ) x))).val
  rw [divisionRationalAdelicUnits_rcoord, GroupScheme.affinePointMap_apply,
    FiniteAlgebraUnits.affinePointsEquiv_naturality]
  change _ = u.val (changeCoefficients a.val.toAlgHom
    (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inl vτ))
      (atPlace F Gd (.inl vτ) x)).val)
  rw [divisionAdelicTensorUnitsEquiv_atPlace_val (E := E), ← divisionTensorAdelesEquiv_place]

/-- The product of the division tests in the signature charts is the product over
the infinite places of the CM field. -/
theorem realDivisionProduct_atPlace (hΦ : IsCMSection E F Φ)
    {m : ℕ} (s : Fin m ≃ (E →+* ℝ))
    (φ : ∀ v : NumberField.InfinitePlace F, PlaceGroupPoints F Gd (.inl v) → ℂ)
    (x : AdelicGroupPoints F Gd) :
    (∏ i, φ (NumberField.InfinitePlace.mk (Φ (s i)))
      ((signaturePlaceChart D C (s i)).symm (realFactorsFinEquiv D C s
        (atPlace ℚ GQ ∞Q (divisionRationalAdelicEquiv D x)) i))) =
      ∏ v, φ v (atPlace F Gd (.inl v) x) := by
  refine Fintype.prod_equiv (s.trans (signaturePlaces hΦ)) _ _ ?_
  intro i
  rw [realFactorsFinEquiv_apply, realFactorsEquiv_atPlace, ContinuousMulEquiv.symm_apply_apply]
  rfl

end Langlands.Shimura.HarrisClozel
