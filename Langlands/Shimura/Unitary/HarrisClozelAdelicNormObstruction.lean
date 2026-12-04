import Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction
import Langlands.Shimura.Unitary.HarrisClozelRegularNormBaseChange

/-! # The obstruction to rationality in the adelic regular twisted norm fibre -/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open NumberField
open scoped NumberField TensorProduct

namespace Langlands.Shimura.HarrisClozel

open Langlands.Algebra

open Langlands.ClassFieldTheory.Global
open Langlands.GroupScheme.WeilGm
open Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution

universe u

variable {E F A : Type u} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (σ.involution.twistedNorm δ))]


local instance : Field (((σ.involution)).normCentralizer δ) := regularNormCentralizerField σ δ hreg.out
local instance : FiniteDimensional E (((σ.involution)).normCentralizer δ) := regularNormCentralizer_finite σ δ
local instance : Algebra.IsQuadraticExtension (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) := regularNorm_isQuadraticExtension σ δ
local instance : FiniteDimensional (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
local instance : NumberField (((σ.involution)).normCentralizer δ) := NumberField.of_module_finite E _
local instance : NumberField (regularNormFixedField σ δ) := NumberField.of_module_finite E _


private def fixedAdeleTensorComm : ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E)) ≃ₐ[(regularNormFixedField σ δ)] (RelativeAdeleRing E (regularNormFixedField σ δ)) :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm E (regularNormFixedField σ δ) (NumberField.AdeleRing (𝓞 E) E)).toRingEquiv) fun _ => rfl


private def centralizerAdeleTensorComm : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))) ≃ₐ[(regularNormFixedField σ δ)] TowerRelativeAdeleRing E (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : (((σ.involution)).normCentralizer δ) ≃ₐ[(regularNormFixedField σ δ)] (((σ.involution)).normCentralizer δ)) (fixedAdeleTensorComm σ δ)).trans
    (Algebra.TensorProduct.comm (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) (RelativeAdeleRing E (regularNormFixedField σ δ)))


/-- Fixed-field tensor units as ordinary idèles of the fixed field. -/
def regularNormFixedIdeles : ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))ˣ ≃* _root_.IdeleGroup (regularNormFixedField σ δ) :=
  (Units.mapEquiv ((fixedAdeleTensorComm σ δ)).toMulEquiv).trans (relativeIdeleBaseChangeMulEquiv (K := E) (L := (regularNormFixedField σ δ)))

/-- Centralizer tensor units as ordinary idèles of the centralizer field. -/
def regularNormIdeles : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E)))ˣ ≃* _root_.IdeleGroup (((σ.involution)).normCentralizer δ) :=
  (Units.mapEquiv ((centralizerAdeleTensorComm σ δ)).toMulEquiv).trans
    ((towerRelativeIdeleBaseChangeMulEquiv E (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ)).trans
      (relativeIdeleBaseChangeMulEquiv (K := (regularNormFixedField σ δ)) (L := (((σ.involution)).normCentralizer δ))))


private theorem fixedAdeleTensorComm_norm (x : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E)))ˣ) :
    Units.mapEquiv ((fixedAdeleTensorComm σ δ)).toMulEquiv ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))) x) =
      TowerRelativeIdeleGroup.norm E (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) (Units.mapEquiv ((centralizerAdeleTensorComm σ δ)).toMulEquiv x) := by
  have h := tensorNormUnits_naturality ((fixedAdeleTensorComm σ δ)).toAlgHom x
  apply Units.ext
  exact (congrArg Units.val h).symm

/-- The norm on the extended quadratic centralizer is the ordinary idèle norm. -/
theorem regularNormFixedIdeles_norm (x : ((((σ.involution)).normCentralizer δ) ⊗[(regularNormFixedField σ δ)] ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E)))ˣ) :
    (regularNormFixedIdeles σ δ) ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))) x) = IdeleGroup.norm (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormIdeles σ δ) x) := by
  change relativeIdeleBaseChangeMulEquiv (Units.mapEquiv ((fixedAdeleTensorComm σ δ)).toMulEquiv ((tensorNormUnits (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))) x)) =
    IdeleGroup.norm (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) (relativeIdeleBaseChangeMulEquiv
      (towerRelativeIdeleBaseChangeMulEquiv E (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) (Units.mapEquiv ((centralizerAdeleTensorComm σ δ)).toMulEquiv x)))
  rw [fixedAdeleTensorComm_norm, towerRelativeIdeleBaseChangeMulEquiv_norm,
    IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv]

/-- Scalar extension of a unit of the fixed field gives its principal idèle. -/
theorem regularNormFixedIdeles_principal (k : (regularNormFixedField σ δ)ˣ) :
    (regularNormFixedIdeles σ δ) ((Units.map (Algebra.TensorProduct.includeLeft : (regularNormFixedField σ δ) →ₐ[E] ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))).toMonoidHom) k) = IdeleGroup.principalIdele (regularNormFixedField σ δ) k := by
  change relativeIdeleBaseChangeMulEquiv (RelativeIdeleGroup.principalIdele E (regularNormFixedField σ δ) k) = _
  exact relativeIdeleBaseChangeMulEquiv_principalIdele k


/-- Two parameters of the adelic regular norm fibre are twisted conjugate
exactly when the corresponding idèles represent the same idelic norm class. -/
theorem isTwistedConjugate_regularNormAdelicFibre_iff (k l : ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))ˣ) :
    IsTwistedConjugate ⊤ ((((σ.involution)).baseChange (NumberField.AdeleRing (𝓞 E) E)).inverseUnits) ((regularNormBaseChangeFixedUnitsVal σ δ (NumberField.AdeleRing (𝓞 E) E)) k * (baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) δ)) ((regularNormBaseChangeFixedUnitsVal σ δ (NumberField.AdeleRing (𝓞 E) E)) l * (baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) δ)) ↔
      (regularNormFixedIdeles σ δ) k / (regularNormFixedIdeles σ δ) l ∈ (IdeleGroup.norm (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ)).range := by
  rw [isTwistedConjugate_regularNormBaseChangeFibre_iff σ δ (NumberField.AdeleRing (𝓞 E) E) k l]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(regularNormIdeles σ δ) x, ?_⟩
    rw [← regularNormFixedIdeles_norm, ← map_div, hx]
  · rintro ⟨x, hx⟩
    refine ⟨((regularNormIdeles σ δ)).symm x, ((regularNormFixedIdeles σ δ)).injective ?_⟩
    rw [regularNormFixedIdeles_norm, ((regularNormIdeles σ δ)).apply_symm_apply, hx, map_div]

/-- The Artin obstruction is trivial precisely when the same-norm fibre
contains a rational representative of the given adelic twisted class. -/
theorem exists_rational_regularNormAdelicFibre_iff (k : ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))ˣ) :
    (∃ l : (regularNormFixedField σ δ)ˣ, IsTwistedConjugate ⊤ ((((σ.involution)).baseChange (NumberField.AdeleRing (𝓞 E) E)).inverseUnits) ((regularNormBaseChangeFixedUnitsVal σ δ (NumberField.AdeleRing (𝓞 E) E)) k * (baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) δ))
        (baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) (regularNormFixedUnitsVal σ δ l * δ))) ↔
      quadraticIdeleNormObstruction (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) ((regularNormFixedIdeles σ δ) k) = 1 := by
  have he (l : (regularNormFixedField σ δ)ˣ) :
      baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) (regularNormFixedUnitsVal σ δ l * δ) = (regularNormBaseChangeFixedUnitsVal σ δ (NumberField.AdeleRing (𝓞 E) E)) ((Units.map (Algebra.TensorProduct.includeLeft : (regularNormFixedField σ δ) →ₐ[E] ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))).toMonoidHom) l) * (baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) δ) := by
    rw [_root_.map_mul, regularNormBaseChangeFixedUnitsVal_principal σ δ (NumberField.AdeleRing (𝓞 E) E) l]
  simp only [he, isTwistedConjugate_regularNormAdelicFibre_iff, regularNormFixedIdeles_principal]
  rw [quadraticIdeleNormObstruction_eq_one_iff]
  constructor
  · rintro ⟨l, x, hx⟩
    exact ⟨l, x, (div_eq_iff_eq_mul.mp hx.symm).trans (mul_comm _ _)⟩
  · rintro ⟨l, x, hx⟩
    refine ⟨l, x, ?_⟩
    exact (div_eq_iff_eq_mul.mpr (hx.trans (mul_comm _ _))).symm

/-- Rational twisted conjugacy in the regular norm fibre is detected after
extension to the adèles. -/
theorem isTwistedConjugate_rationalRegularNormFibre_iff_adelic (k l : (regularNormFixedField σ δ)ˣ) :
    IsTwistedConjugate ⊤ ((σ.involution)).inverseUnits
        (regularNormFixedUnitsVal σ δ k * δ) (regularNormFixedUnitsVal σ δ l * δ) ↔
      IsTwistedConjugate ⊤ ((((σ.involution)).baseChange (NumberField.AdeleRing (𝓞 E) E)).inverseUnits)
        (baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) (regularNormFixedUnitsVal σ δ k * δ))
        (baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) (regularNormFixedUnitsVal σ δ l * δ)) := by
  have he (m : (regularNormFixedField σ δ)ˣ) :
      baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) (regularNormFixedUnitsVal σ δ m * δ) = (regularNormBaseChangeFixedUnitsVal σ δ (NumberField.AdeleRing (𝓞 E) E)) ((Units.map (Algebra.TensorProduct.includeLeft : (regularNormFixedField σ δ) →ₐ[E] ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))).toMonoidHom) m) * (baseChangeUnit (NumberField.AdeleRing (𝓞 E) E) δ) := by
    rw [_root_.map_mul, regularNormBaseChangeFixedUnitsVal_principal σ δ (NumberField.AdeleRing (𝓞 E) E) m]
  rw [isTwistedConjugate_regularNormFibre_iff, he k, he l,
    isTwistedConjugate_regularNormAdelicFibre_iff, regularNormFixedIdeles_principal,
    regularNormFixedIdeles_principal, ← map_div]
  exact (principalIdele_mem_quadraticNorm_range_iff (regularNormFixedField σ δ) (((σ.involution)).normCentralizer δ) (k / l)).symm

end Langlands.Shimura.HarrisClozel
