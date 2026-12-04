import Langlands.Shimura.Unitary.HarrisClozelOrdinaryGramObstruction
import Langlands.Shimura.Unitary.HarrisClozelRegularNormEmbeddings
import Langlands.Shimura.Unitary.HarrisClozelAdelicNormObstruction
import Langlands.Shimura.Unitary.UnitaryOrdinaryConjugacy

/-! # Rational realization of regular unitary Gram parameters -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 3000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

open NumberField
open scoped TensorProduct
open Langlands.CentralSimple Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.ClassFieldTheory.Global Langlands.Global
open Langlands.Shimura.AlgebraInvolution Langlands.JacquetLanglands Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity
open Langlands.Algebra

namespace Langlands.Shimura.HarrisClozel

universe u

variable {E F A : Type u} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (σ.involution.twistedNorm δ))]

set_option hygiene false in
local notation "s" => σ.involution
set_option hygiene false in
local notation "a" => (s).twistedNorm δ
set_option hygiene false in
local notation "C" => (s).normCentralizer δ
set_option hygiene false in
local notation "C₀" => regularNormFixedField σ δ

private local instance : Field C := regularNormCentralizerField σ δ hreg.out
private local instance : Algebra F C := regularNormCentralizerCMAlgebra σ δ
private local instance : IsScalarTower E F C where
  smul_assoc x y z := Subtype.ext (smul_assoc x y z.val)
private local instance : FiniteDimensional F C :=
  FiniteDimensional.of_injective
    (Subalgebra.centralizer F {(a).val}).val.toLinearMap Subtype.val_injective
private local instance : FiniteDimensional E C := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension C₀ C := regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional C₀ C :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField C := NumberField.of_module_finite E _
private local instance : NumberField C₀ := NumberField.of_module_finite E _

set_option hygiene false in
local notation "R" => NumberField.AdeleRing (𝓞 E) E
set_option hygiene false in
local notation "S" => C₀ ⊗[E] R
set_option hygiene false in
local notation "B" => C ⊗[C₀] S
set_option hygiene false in
local notation "sR" => (s).baseChange R
set_option hygiene false in
local notation "β" => regularNormBaseChangeFixedUnitsVal σ δ R
set_option hygiene false in
local notation "i₀" => regularNormFixedUnitsVal σ δ
set_option hygiene false in
local notation "α" => regularNormTensorUnitsVal σ δ R
set_option hygiene false in
local notation "kExt" => Units.map (Algebra.TensorProduct.includeLeft : C₀ →ₐ[E] S).toMonoidHom

private def gramFirstKind : FirstKindInvolution E A :=
  ⟨(s).linear, (s).map_one, (s).map_mul, (s).involutive⟩

private theorem gramFirstKind_onCenter (z : F) :
    gramFirstKind σ (algebraMap F A z) = algebraMap F A (conjugation E F z) := by
  change (s) (algebraMap F A z) = _
  rw [σ.onCenter, conjugation_unique E F _ (cmConjugation_ne_one E F)]

/-- In the regular norm centralizer, the parameter of an adelic Gram value has
trivial quadratic Artin obstruction. -/
theorem regularNormGram_obstruction_eq_one
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal)
    (k : Sˣ) (x : (R ⊗[E] A)ˣ) (hx : (sR).leftGram x = β k) :
    quadraticIdeleNormObstruction C₀ C (regularNormFixedIdeles σ δ k) = 1 := by
  have hv : (chosenInfinitePlaceAbove (L := F) (infinitePlaceBelow (K := E) w)).IsRamified E :=
    NumberField.InfinitePlace.isRamified_iff.mpr ⟨IsTotallyComplex.isComplex _, IsTotallyReal.isReal _⟩
  let ε : C →ₐ[F] A := (Subalgebra.centralizer F {(a).val}).val
  let ι : C₀ →ₐ[E] C := (C₀).val
  let e := regularNormFixedFieldCMBaseChangeEquiv σ δ
  have hι (l : C₀) : e ((1 : F) ⊗ₜ[E] l) = ι l := by
    rw [show e ((1 : F) ⊗ₜ[E] l) = algebraMap F C 1 * l.val from
      regularNormFixedFieldCMBaseChangeEquiv_tmul σ δ 1 l, _root_.map_one, one_mul]
    rfl
  have hd : Module.finrank F A = Module.finrank F C ^ 2 := by
    rw [regularNormCentralizer_finrank_cm σ δ, pow_two]
    exact finrank_eq_reducedDegree_mul_self F A
  let b := Units.mapEquiv (Algebra.TensorProduct.comm E C₀ R).toMulEquiv k
  change quadraticIdeleNormObstruction C₀ C
    (relativeIdeleBaseChangeMulEquiv (K := E) (L := C₀) b) = 1
  apply ordinaryGram_quadraticIdeleNormObstruction_eq_one (gramFirstKind σ)
    (gramFirstKind_onCenter σ) hd ε e ι hι 1 (by simp) w hw hv b x
  change ((1 : R) ⊗ₜ[E] (1 : A)) * (adelicGramFixedFieldUnit ε ι b : R ⊗[E] A) =
    ((sR).leftGram x : R ⊗[E] A)
  rw [← Algebra.TensorProduct.one_def, one_mul, hx]
  exact congrArg Units.val (regularNormBaseChangeFixedUnitsVal_eq_map σ δ R k).symm

/-- An adelic Gram value in the fixed field of a regular unitary norm differs
from a rational Gram value by a quadratic norm. -/
theorem exists_rational_regularNormGramParameter
    (ha : a ∈ (s).unitary)
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal)
    (k : Sˣ) (x : (R ⊗[E] A)ˣ) (hx : (sR).leftGram x = β k) :
    ∃ (l : C₀ˣ) (z : Bˣ) (y : Aˣ),
      k = kExt l * tensorNormUnits C₀ C S z ∧ (s).leftGram y = i₀ l := by
  obtain ⟨l, c, hc⟩ := (quadraticIdeleNormObstruction_eq_one_iff C₀ C _).mp
    (regularNormGram_obstruction_eq_one σ δ w hw k x hx)
  let e := regularNormIdeles σ δ
  let z := e.symm c
  have hk : k = kExt l * tensorNormUnits C₀ C S z := by
    apply (regularNormFixedIdeles σ δ).injective
    rw [_root_.map_mul, regularNormFixedIdeles_principal, regularNormFixedIdeles_norm]
    change regularNormFixedIdeles σ δ k =
      IdeleGroup.principalIdele C₀ l * IdeleGroup.norm C₀ C (e (e.symm c))
    rw [e.apply_symm_apply, hc]
  let t := α z
  let b := β (kExt l)
  have ht : Commute t b := regularNormTensorUnitsVal_commute_fixedUnit σ δ R z (kExt l)
  have hx' : (sR).leftGram x = b * (t * (sR).units t) := by
    rw [hx, hk, _root_.map_mul, regularNormBaseChangeFixedUnitsVal_norm_of_unitary σ δ R ha]
  let x' := t⁻¹ * x
  have hGram : (sR).leftGram x' = b := by
    calc
      (sR).leftGram x' = t⁻¹ * (b * (t * (sR).units t)) * ((sR).units t)⁻¹ := by
        rw [leftGram_mul, hx', units_inv]
      _ = t⁻¹ * b * t := by group
      _ = b := by rw [ht.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
  have hB : (1 : R) ⊗ₜ[E] ((i₀ l : Aˣ) : A) = (x' : R ⊗[E] A) * (sR) x' := by
    have h := hGram
    change (sR).leftGram x' = β (kExt l) at h
    rw [regularNormBaseChangeFixedUnitsVal_principal] at h
    exact congrArg Units.val h.symm
  have hsym : gramFirstKind σ (i₀ l : A) = (i₀ l : A) := by
    apply Algebra.TensorProduct.includeRight_injective (algebraMap E R).injective
    change (1 : R) ⊗ₜ[E] ((s) (i₀ l : A)) = (1 : R) ⊗ₜ[E] (i₀ l : A)
    rw [← baseChange_tmul, hB, apply_mul, apply_apply]
  have hAt (Q : Type u) [CommRing Q] [Algebra E Q] (f : R →ₐ[E] Q) :
      ∃ y : (Q ⊗[E] A)ˣ, (1 : Q) ⊗ₜ[E] (i₀ l : A) =
        (y : Q ⊗[E] A) * (gramFirstKind σ).baseChange Q y := by
    let m := changeCoefficients (A := A) f
    refine ⟨Units.map m.toMonoidHom x', ?_⟩
    have h := congrArg m hB
    rw [_root_.map_mul, changeCoefficients_involution, changeCoefficients_tmul, _root_.map_one] at h
    exact h
  have hlocal (v : Place E) :
      ∃ y : (placeCompletion E v ⊗[E] A)ˣ, (1 : placeCompletion E v) ⊗ₜ[E] (i₀ l : A) =
        (y : placeCompletion E v ⊗[E] A) * (gramFirstKind σ).baseChange (placeCompletion E v) y := by
    exact hAt (placeCompletion E v) (adeleProjection E v)
  obtain ⟨y, hy⟩ := numberFieldLandherr E F A (gramFirstKind σ) (gramFirstKind_onCenter σ)
    (i₀ l) hsym hlocal
  exact ⟨l, z, y, hk, Units.ext hy.symm⟩

omit hreg in
/-- Rational unitary representatives of the adelic unitary classes in the ambient
adelic class of the twisted norm `a`: whenever an adelic unit `x` conjugates `1 ⊗ a`
into the adelic unitary group, some rational unit `y` conjugates `a` into the rational
unitary group, and the image of `y⁻¹ a y` is conjugate to `x⁻¹ (1 ⊗ a) x` by an
adelic unitary point. -/
def HasRationalUnitaryRepresentatives : Prop :=
  ∀ x : (R ⊗[E] A)ˣ, x⁻¹ * baseChangeUnit R a * x ∈ (sR).unitary →
    ∃ y : Aˣ, y⁻¹ * a * y ∈ (s).unitary ∧
      IsTwistedConjugate (sR).unitary (MonoidHom.id (R ⊗[E] A)ˣ)
        (baseChangeUnit R (y⁻¹ * a * y)) (x⁻¹ * baseChangeUnit R a * x)

/-- An adelic unitary conjugate of the regular norm by an ambient adelic unit
is unitary-conjugate to a rational representative in the same ambient class. -/
theorem exists_rational_unitaryConjugate_of_regularNorm
    (ha : a ∈ (s).unitary)
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal)
    (x : (R ⊗[E] A)ˣ) (hx : x⁻¹ * baseChangeUnit R a * x ∈ (sR).unitary) :
    ∃ y : Aˣ, y⁻¹ * a * y ∈ (s).unitary ∧
      IsTwistedConjugate (sR).unitary (MonoidHom.id (R ⊗[E] A)ˣ)
        (baseChangeUnit R (y⁻¹ * a * y)) (x⁻¹ * baseChangeUnit R a * x) := by
  let aR := (sR).twistedNorm (baseChangeUnit R δ)
  have haR : aR ∈ (sR).unitary := regularNormBaseChange_mem_unitary σ δ R ha
  have hxR : x⁻¹ * aR * x ∈ (sR).unitary := by
    change x⁻¹ * (sR).twistedNorm (baseChangeUnit R δ) * x ∈ (sR).unitary
    rwa [twistedNorm_baseChange]
  obtain ⟨k, hk⟩ := exists_regularNormBaseChangeFixedUnitsVal_of_unitary σ δ R ha
    ((sR).leftGram x) (((sR).conj_mem_unitary_iff_leftGram_commute haR x).mp hxR)
    ((sR).units_leftGram x)
  obtain ⟨l, z, y, hl, hy⟩ := exists_rational_regularNormGramParameter σ δ ha w hw k x hk.symm
  refine ⟨y, ((s).conj_mem_unitary_iff_leftGram_commute ha y).mpr ?_, ?_⟩
  · rw [hy]
    exact Commute.units_of_val (((s).mem_normCentralizer_iff δ _).mp
      (algebraMap C₀ C l.val).property)
  · rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, ← twistedNorm_baseChange]
    apply ((sR).unitaryConjugate_iff_leftGram_congr aR (baseChangeUnit R y) x).mpr
    let t := α z
    have ht := regularNormTensorUnitsVal_commute_fixedUnit σ δ R z (kExt l)
    have hyR : (sR).leftGram (baseChangeUnit R y) = β (kExt l) := by
      rw [regularNormBaseChangeFixedUnitsVal_principal, ← hy]
      apply Units.ext
      rw [leftGram, Units.val_mul, baseChangeUnit_val, baseChangeUnit_val]
      change ((1 : R) ⊗ₜ[E] (y : A)) * (sR) ((1 : R) ⊗ₜ[E] (y : A)) =
        (1 : R) ⊗ₜ[E] ((y : A) * (s) y)
      rw [baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    refine ⟨t, regularNormTensorUnitsVal_commute σ δ R z, ?_⟩
    rw [← hk, hl, _root_.map_mul, regularNormBaseChangeFixedUnitsVal_norm_of_unitary σ δ R ha, hyR]
    exact (by rw [ht.eq, mul_assoc] : t * β (kExt l) * (sR).units t =
      β (kExt l) * (t * (sR).units t)).symm

/-- A regular unitary twisted norm whose centralizer has a real place in the fixed
field `C₀` has rational unitary representatives in every adelic unitary class of its
ambient adelic class. -/
theorem hasRationalUnitaryRepresentatives_of_regularNorm
    (ha : a ∈ (s).unitary)
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) :
    HasRationalUnitaryRepresentatives σ δ :=
  fun x hx => exists_rational_unitaryConjugate_of_regularNorm σ δ ha w hw x hx

end Langlands.Shimura.HarrisClozel
