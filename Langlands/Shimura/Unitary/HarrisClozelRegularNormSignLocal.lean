import Langlands.Shimura.Unitary.HarrisClozelAdelicNormObstruction
import Langlands.ClassFieldTheory.Global.RelativeArchimedeanIdele
import Langlands.Global.AdelicGroupLocalPoints

/-! # Local support of the real sign in a regular twisted norm fibre -/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open NumberField
open scoped TensorProduct
open Langlands.ClassFieldTheory.Global Langlands.Global Langlands.JacquetLanglands
open Langlands.Shimura.AlgebraInvolution
open GlobalClassFieldTheory.Reciprocity

namespace Langlands.Shimura.HarrisClozel

universe u

variable {E F A : Type u} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (σ.involution.twistedNorm δ))]


local instance : Field ((σ.involution).normCentralizer δ) := regularNormCentralizerField σ δ hreg.out
local instance : FiniteDimensional E ((σ.involution).normCentralizer δ) := regularNormCentralizer_finite σ δ
local instance : NumberField (regularNormFixedField σ δ) := NumberField.of_module_finite E _
local instance : NumberField ((σ.involution).normCentralizer δ) := NumberField.of_module_finite E _
local instance : Algebra.IsQuadraticExtension (regularNormFixedField σ δ) ((σ.involution).normCentralizer δ) := regularNorm_isQuadraticExtension σ δ
local instance : FiniteDimensional (regularNormFixedField σ δ) ((σ.involution).normCentralizer δ) :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)


/-- In the fixed-field parameter of a regular twisted norm fibre, use the
idèle supported at `w` with value `-1`. -/
def regularNormSignParameter (w : NumberField.InfinitePlace (regularNormFixedField σ δ)) : ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))ˣ :=
  ((regularNormFixedIdeles σ δ)).symm (IdeleGroup.infinitePlaceIdele w (-1))

/-- At a real place of the fixed field, the sign parameter has nontrivial
quadratic Artin sign because the centralizer field is totally complex. -/
theorem regularNormSignParameter_sign (w : NumberField.InfinitePlace (regularNormFixedField σ δ)) (hw : w.IsReal) :
    quadraticIdeleNormSign (regularNormFixedField σ δ) ((σ.involution).normCentralizer δ) ((regularNormFixedIdeles σ δ) (regularNormSignParameter σ δ w)) = -1 := by
  rw [regularNormSignParameter, ((regularNormFixedIdeles σ δ)).apply_symm_apply]
  let : Algebra F ((σ.involution).normCentralizer δ) := inferInstanceAs
    (Algebra F (Subalgebra.centralizer F {(σ.involution.twistedNorm δ).val}))
  let : IsTotallyComplex ((σ.involution).normCentralizer δ) := isTotallyComplex_of_algebra F ((σ.involution).normCentralizer δ)
  apply quadraticIdeleNormSign_infinitePlaceIdele_neg_one (regularNormFixedField σ δ) ((σ.involution).normCentralizer δ) w
  rw [NumberField.InfinitePlace.isRamified_iff, chosenInfinitePlaceAbove_comap]
  exact ⟨IsTotallyComplex.isComplex _, hw⟩

private theorem regularNormSignParameter_comm (w : NumberField.InfinitePlace (regularNormFixedField σ δ)) :
    Units.mapEquiv (Algebra.TensorProduct.comm E (regularNormFixedField σ δ) (NumberField.AdeleRing (𝓞 E) E)).toMulEquiv
      (regularNormSignParameter σ δ w) = relativeArchimedeanIdele (K := E) w (-1) := by
  let e := relativeIdeleBaseChangeMulEquiv (K := E) (L := (regularNormFixedField σ δ))
  apply e.injective
  change (regularNormFixedIdeles σ δ) (((regularNormFixedIdeles σ δ)).symm (IdeleGroup.infinitePlaceIdele w (-1))) =
    e (e.symm (IdeleGroup.infinitePlaceIdele w (-1)))
  rw [((regularNormFixedIdeles σ δ)).apply_symm_apply, e.apply_symm_apply]

private theorem changeCoefficients_regularNormFixedUnit_of_component_eq_one
    {Q : Type u} [CommRing Q] [Algebra E Q] (f : (NumberField.AdeleRing (𝓞 E) E) →ₐ[E] Q) (k : ((regularNormFixedField σ δ) ⊗[E] (NumberField.AdeleRing (𝓞 E) E))ˣ)
    (hk : Algebra.TensorProduct.map f (AlgHom.id E (regularNormFixedField σ δ))
      ((Algebra.TensorProduct.comm E (regularNormFixedField σ δ) (NumberField.AdeleRing (𝓞 E) E)) k.val) = 1) :
    changeCoefficients (A := A) f ((regularNormBaseChangeFixedUnitsVal σ δ (NumberField.AdeleRing (𝓞 E) E)) k).val = 1 := by
  rw [regularNormBaseChangeFixedUnitsVal_eq_map]
  let z := (Algebra.TensorProduct.comm E (regularNormFixedField σ δ) (NumberField.AdeleRing (𝓞 E) E)) k.val
  change changeCoefficients f (Algebra.TensorProduct.map (AlgHom.id E (NumberField.AdeleRing (𝓞 E) E)) (((((σ.involution).normCentralizer δ)).val.comp ((regularNormFixedField σ δ)).val)) z) = 1
  have h (x : (NumberField.AdeleRing (𝓞 E) E) ⊗[E] (regularNormFixedField σ δ)) :
      changeCoefficients f (Algebra.TensorProduct.map (AlgHom.id E (NumberField.AdeleRing (𝓞 E) E)) (((((σ.involution).normCentralizer δ)).val.comp ((regularNormFixedField σ δ)).val)) x) =
        Algebra.TensorProduct.map (AlgHom.id E Q) (((((σ.involution).normCentralizer δ)).val.comp ((regularNormFixedField σ δ)).val))
          (Algebra.TensorProduct.map f (AlgHom.id E (regularNormFixedField σ δ)) x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r y =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, changeCoefficients_tmul]
  rw [h, hk, _root_.map_one]

/-- The sign parameter of the regular norm fibre affects only the completion
under its chosen place of the fixed field. -/
theorem regularNormSignParameter_evaluate_eq_one (w : NumberField.InfinitePlace (regularNormFixedField σ δ)) (v : Place E)
    (hv : v ≠ Sum.inl (infinitePlaceBelow (K := E) w)) :
    changeCoefficients (A := A) (adeleProjection E v)
      ((regularNormBaseChangeFixedUnitsVal σ δ (NumberField.AdeleRing (𝓞 E) E)) (regularNormSignParameter σ δ w)).val = 1 := by
  apply changeCoefficients_regularNormFixedUnit_of_component_eq_one σ δ
  have h := congrArg Units.val (regularNormSignParameter_comm σ δ w)
  change (Algebra.TensorProduct.comm E (regularNormFixedField σ δ) (NumberField.AdeleRing (𝓞 E) E)) (regularNormSignParameter σ δ w).val =
    (relativeArchimedeanIdele (K := E) w (-1)).val at h
  rw [h]
  rcases v with v | v
  · exact congrArg Units.val (relativeArchimedeanIdele_infiniteComponent_eq_one (K := E)
      w (-1) v (fun hv' => hv (congrArg Sum.inl hv')))
  · exact congrArg Units.val (relativeArchimedeanIdele_finiteComponent_eq_one (K := E)
      w (-1) v)

theorem regularNormSignParameter_evaluate_mul (w : NumberField.InfinitePlace (regularNormFixedField σ δ)) (v : Place E)
    (hv : v ≠ Sum.inl (infinitePlaceBelow (K := E) w)) (x : ((NumberField.AdeleRing (𝓞 E) E) ⊗[E] A)ˣ) :
    changeCoefficients (A := A) (adeleProjection E v)
      ((regularNormBaseChangeFixedUnitsVal σ δ (NumberField.AdeleRing (𝓞 E) E)) (regularNormSignParameter σ δ w) * x).val =
    changeCoefficients (A := A) (adeleProjection E v) x.val := by
  rw [Units.val_mul, _root_.map_mul, regularNormSignParameter_evaluate_eq_one σ δ w v hv, one_mul]

end Langlands.Shimura.HarrisClozel
