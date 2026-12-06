import Langlands.Shimura.Unitary.HarrisClozelSignAdelicFibre
import Langlands.TraceFormula.AdelicPlaceFactorization
import Langlands.GroupScheme.Rational.NumberFieldWeilCocycleTransfer

/-! # The real sign translation fixes the complementary division adelic factor -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open CategoryTheory NumberField IsDedekindDomain
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.ClassFieldTheory.Global Langlands.Global Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open GlobalClassFieldTheory

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]

omit [NumberField E] in
private theorem infinitePlace_comap_injective_cm :
    Function.Injective (fun w : NumberField.InfinitePlace F => w.comap (algebraMap E F)) := by
  let : IsCMField F := IsCMField.ofCMExtension E F
  let e := CMExtension.equivMaximalRealSubfield E F
  have he (w : NumberField.InfinitePlace F) :
      infinitePlaceEquiv e (IsCMField.equivInfinitePlace F w) = w.comap (algebraMap E F) := by
    ext x
    rfl
  intro v w h
  apply (IsCMField.equivInfinitePlace F).injective
  apply (infinitePlaceEquiv e).injective
  exact (he v).trans (h.trans (he w).symm)

private def divisionCompletionMap (p : Place F) :
    placeCompletion E (Langlands.Global.restrictPlace E F p) →+* placeCompletion F p :=
  match p with
  | .inl v => infiniteCompletionMap (algebraMap E F) v
  | .inr q => FiniteExtension.completionMap (q.under (𝓞 E)) q

variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]

/-- The local coefficient map on division algebra tensors at a place of the CM field. -/
def divisionPlaceTensorMap (p : Place F) :
    (placeCompletion E (Langlands.Global.restrictPlace E F p) ⊗[E] A) →+*
      (placeCompletion F p ⊗[F] A) := by
  let B := placeCompletion F p
  letI : Algebra E B := ((algebraMap F B).comp (algebraMap E F)).toAlgebra
  letI : IsScalarTower E F B := .of_algebraMap_eq' rfl
  let f : placeCompletion E (Langlands.Global.restrictPlace E F p) →ₐ[E] B :=
    { divisionCompletionMap p with
      commutes' := fun x => by
        change divisionCompletionMap p (algebraMap E
          (placeCompletion E (Langlands.Global.restrictPlace E F p)) x) =
            algebraMap F (placeCompletion F p) (algebraMap E F x)
        cases p with
        | inl v => exact infiniteCompletionMap_coe (algebraMap E F) v x
        | inr q => exact FiniteExtension.completionMap_coe (q.under (𝓞 E)) q x }
  let i : B →ₐ[F] B ⊗[F] A := Algebra.TensorProduct.includeLeft
  let j : A →ₐ[F] B ⊗[F] A := Algebra.TensorProduct.includeRight
  exact (Algebra.TensorProduct.lift ((i.restrictScalars E).comp f)
    (j.restrictScalars E) (fun x y => by
      change (f x ⊗ₜ[F] (1 : A)) * ((1 : B) ⊗ₜ[F] y) =
        ((1 : B) ⊗ₜ[F] y) * (f x ⊗ₜ[F] (1 : A))
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])).toRingHom

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]

omit [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F] in
/-- Adelic scalar extension commutes with the two completion projections. -/
theorem divisionTensorAdelesEquiv_place (p : Place F) (x : Adeles E ⊗[E] A) :
    AlgebraInvolution.changeCoefficients (adeleProjection F p)
        (divisionTensorAdelesEquiv E F A x) =
      divisionPlaceTensorMap p
        (AlgebraInvolution.changeCoefficients (adeleProjection E (Langlands.Global.restrictPlace E F p)) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [divisionTensorAdelesEquiv_tmul, AlgebraInvolution.changeCoefficients_tmul,
      divisionPlaceTensorMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    congr 1
    cases p <;> rfl

variable [FiniteDimensional F A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "e" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

omit [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F] in
/-- Evaluation of division group points at a CM completion in real-base tensor coordinates. -/
theorem divisionAdelicTensorUnitsEquiv_atPlace_val (p : Place F)
    (x : AdelicGroupPoints F Gd) :
    (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F p)
      (atPlace F Gd p x)).val =
        divisionPlaceTensorMap p
          (AlgebraInvolution.changeCoefficients (A := A)
            (adeleProjection E (Langlands.Global.restrictPlace E F p)) (e x).val) := by
  have h := congrArg Units.val (FiniteAlgebraUnits.affinePointsEquiv_naturality
    (Module.finBasis F A) (CommAlgCat.ofHom (adeleProjection F p)) x)
  change (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F p)
      (atPlace F Gd p x)).val = AlgebraInvolution.changeCoefficients (adeleProjection F p)
        (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
          (CommAlgCat.of F (Adeles F)) x).val at h
  rw [h, ← divisionTensorAdelesEquiv_place]
  exact congrArg (AlgebraInvolution.changeCoefficients (A := A) (adeleProjection F p))
    ((divisionTensorAdelesEquiv E F A).apply_symm_apply _).symm

end Langlands.Shimura.HarrisClozel

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) (δ : Aˣ)
  [Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
private local instance : FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

variable (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
  (v : NumberField.InfinitePlace F)
  (hv : v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w)

include hv

/-- In the CM-field coordinates the real sign is trivial at every place
except the complex place over its real base place. -/
theorem divisionRegularNormSignUnit_atPlace_of_ne (p : Place F) (hp : p ≠ .inl v) :
    atPlace F Gd p (divisionRegularNormSignUnit D δ w).val = 1 := by
  have hb : Langlands.Global.restrictPlace E F p ≠ .inl (infinitePlaceBelow (K := E) w) := by
    cases p with
    | inl q =>
      intro h
      apply hp
      exact congrArg Sum.inl (infinitePlace_comap_injective_cm (E := E)
        ((Sum.inl_injective h).trans hv.symm))
    | inr q => exact Sum.inr_ne_inl
  have hs := divisionRegularNormSignUnit_mul_evaluate D δ w
    (Langlands.Global.restrictPlace E F p) hb (1 : Nd)
  rw [mul_one] at hs
  let k := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F p)
  apply k.injective
  apply Units.ext
  change (k (atPlace F Gd p (divisionRegularNormSignUnit D δ w).val)).val = (k 1).val
  have h1 : (k 1).val = (k (atPlace F Gd p ((1 : Nd).val))).val :=
    congrArg (fun z : PlaceGroupPoints F Gd p => (k z).val) (map_one (atPlace F Gd p)).symm
  rw [h1]
  exact (divisionAdelicTensorUnitsEquiv_atPlace_val p _).trans
    ((congrArg (divisionPlaceTensorMap (E := E) (A := A) p) hs).trans
      (divisionAdelicTensorUnitsEquiv_atPlace_val p _).symm)

/-- Multiplication by the sign leaves the complementary factor of every full
division adelic point unchanged. -/
theorem divisionRegularNormSignUnit_mul_complement (x : AdelicGroupPoints F Gd) :
    ((adelicPlaceDecomposition F Gd (.inl v)).symm
      ((divisionRegularNormSignUnit D δ w).val * x)).2 =
      ((adelicPlaceDecomposition F Gd (.inl v)).symm x).2 := by
  let e := adelicPlaceDecomposition F Gd (.inl v)
  let s := (divisionRegularNormSignUnit D δ w).val
  change (e.symm (s * x)).2 = (e.symm x).2
  obtain ⟨a, ha⟩ := (mem_range_ofPlace_iff F Gd (.inl v) s).mpr
    (divisionRegularNormSignUnit_atPlace_of_ne D δ w v hv)
  have hs : e.symm s = (a, 1) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change s = ofPlace F Gd (.inl v) a * 1
    rw [mul_one, ha]
  have hm : e.symm (s * x) = e.symm s * e.symm x := map_mul e.symm s x
  rw [hm, hs]
  exact one_mul _

end Langlands.Shimura.HarrisClozel
