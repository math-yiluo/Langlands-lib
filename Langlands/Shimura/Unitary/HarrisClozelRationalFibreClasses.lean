import Langlands.Shimura.Unitary.HarrisClozelNormOneFibreClasses

/-! # Rational points of a regular twisted norm fibre of the norm-one division group

The rational points of the Harris division group are the units of the division algebra, and
their real-base tensor coordinates are scalar extensions of these units. In one regular twisted
norm fibre of the norm-one group, the rational points have principal quadratic idèle norm
classes, every principal class contains a rational point, and two rational points are twisted
conjugate under the rational norm-one points exactly when their classes agree. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField CategoryTheory Opposite
open scoped TensorProduct
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.HarrisClozel

section Coordinates

open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

variable (A) in
/-- Rational points of the Harris division group are the units of the division algebra. -/
def divisionRationalUnitsEquiv : RationalGroupPoints F Gd ≃* Aˣ :=
  (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F)).trans
    (Units.mapEquiv (Algebra.TensorProduct.lid F A).toRingEquiv.toMulEquiv)

omit [IsTotallyComplex F] [FiniteDimensional F A] in
private theorem tensorMap_ofId_eq (y : F ⊗[F] A) :
    Algebra.TensorProduct.map (Algebra.ofId F (Adeles F)) (AlgHom.id F A) y =
      (1 : Adeles F) ⊗ₜ[F] Algebra.TensorProduct.lid F A y := by
  induction y using TensorProduct.inductionOn with
  | tmul c a =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, AlgHom.id_apply,
      Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add y z hy hz => rw [map_add, hy, hz, map_add, TensorProduct.tmul_add]

omit [IsTotallyComplex F] in
private theorem affinePointsEquiv_rational (x : RationalGroupPoints F Gd) :
    FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F (Adeles F))
        (AdelicGroupPoints.rational F Gd x) =
      Units.map (Algebra.TensorProduct.map (Algebra.ofId F (Adeles F))
          (AlgHom.id F A)).toMonoidHom
        (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F) x) := by
  rw [AdelicGroupPoints.rational, GroupScheme.affinePointMap_apply]
  exact FiniteAlgebraUnits.affinePointsEquiv_naturality _ _ x

omit [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F] in
/-- The real-base tensor coordinate of a rational point is the scalar extension of its
unit. -/
theorem divisionAdelicTensorUnitsEquiv_rational (x : RationalGroupPoints F Gd) :
    coord (AdelicGroupPoints.rational F Gd x) =
      baseChangeUnit (Adeles E) (divisionRationalUnitsEquiv A x) := by
  have h1 : (coord (AdelicGroupPoints.rational F Gd x)).val =
      (divisionTensorAdelesEquiv E F A).symm
        (Algebra.TensorProduct.map (Algebra.ofId F (Adeles F)) (AlgHom.id F A)
          (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F)
            x).val) := by
    rw [divisionAdelicTensorUnitsEquiv, MulEquiv.trans_apply, affinePointsEquiv_rational]
    rfl
  apply Units.ext
  rw [h1, tensorMap_ofId_eq, baseChangeUnit_val]
  apply (divisionTensorAdelesEquiv E F A).injective
  rw [AlgEquiv.apply_symm_apply, divisionTensorAdelesEquiv_tmul, _root_.map_one]
  rfl

end Coordinates

section RationalFibre

open Langlands.ClassFieldTheory.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) (δ : Aˣ)

local notation "σ" => D.toSecondKindInvolution
local notation "s" => D.involution.baseChange (Adeles E)
local notation "K" => regularNormFixedField D.toSecondKindInvolution δ
local notation "Lδ" => D.toSecondKindInvolution.involution.normCentralizer δ
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "N₀" => (s).twistedNorm (baseChangeUnit (Adeles E) δ)
local notation "fib" => regularNormBaseChangeFibreEquiv D.toSecondKindInvolution δ (Adeles E)
local notation "inc" => regularNormFixedUnitsVal D.toSecondKindInvolution δ

omit [IsTotallyReal E] in
private theorem baseChangeUnit_adeles_injective :
    Function.Injective (baseChangeUnit (Adeles E) : Aˣ →* (Adeles E ⊗[E] A)ˣ) := by
  intro a b h
  apply Units.ext
  exact Algebra.TensorProduct.includeRight_injective (algebraMap E (Adeles E)).injective
    (congrArg Units.val h)

omit [IsScalarTower E F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
private theorem baseChangeUnit_twistedConj (a b : Aˣ) :
    twistedConj (s).inverseUnits (baseChangeUnit (Adeles E) a) (baseChangeUnit (Adeles E) b) =
      baseChangeUnit (Adeles E) (twistedConj D.involution.inverseUnits a b) := by
  have hθ : (s).inverseUnits (baseChangeUnit (Adeles E) a) =
      baseChangeUnit (Adeles E) (D.involution.inverseUnits a) := by
    apply Units.ext
    rfl
  rw [twistedConj_apply, twistedConj_apply, hθ, ← _root_.map_inv, ← _root_.map_mul,
    ← _root_.map_mul]

omit [Algebra.IsCentral F A] in
private theorem coord_normOne_twistedConj (g x : Nd) :
    coord (twistedConj θN g x).val =
      twistedConj (s).inverseUnits (coord g.val) (coord x.val) := by
  have ht : coord (θN g).val = (s).inverseUnits (coord g.val) :=
    divisionAdelicTensorUnitsEquiv_involution D g.val
  rw [twistedConj_apply, twistedConj_apply, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, _root_.map_mul, _root_.map_mul, _root_.map_inv, ht]

omit [Algebra.IsCentral F A] in
/-- A rational point lies in the regular twisted norm fibre of `δ` exactly when its unit in
the division algebra has the twisted norm of `δ`. -/
theorem rationalNormOne_mem_fibre_iff (q : RationalGroupPoints F Gd) :
    (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀ ↔
      D.involution.twistedNorm (divisionRationalUnitsEquiv A q) =
        D.involution.twistedNorm δ := by
  rw [rationalNormOne_val, divisionAdelicTensorUnitsEquiv_rational,
    twistedNorm_baseChange, twistedNorm_baseChange]
  exact baseChangeUnit_adeles_injective.eq_iff

variable [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

private local instance : Field Lδ := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E Lδ := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension K Lδ :=
  regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional K Lδ :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField Lδ := NumberField.of_module_finite E _
private local instance : NumberField K := NumberField.of_module_finite E _

/-- A rational point of the fibre whose unit is `k δ`, for a unit `k` of the fixed field,
has the quadratic idèle norm class of the principal idèle of `k`. -/
theorem divisionNormOneFibreClass_rationalNormOne_eq (q : RationalGroupPoints F Gd)
    (hq : (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀) (k : Kˣ)
    (hk : divisionRationalUnitsEquiv A q = inc k * δ) :
    divisionNormOneFibreClass D δ (rationalNormOne F Gd q) hq =
      QuotientGroup.mk (IdeleGroup.principalIdele K k) := by
  have hp : divisionNormOneFibreParameter D δ (rationalNormOne F Gd q) hq =
      Units.map (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] Adeles E).toMonoidHom k := by
    rw [divisionNormOneFibreParameter, Equiv.symm_apply_eq]
    apply Subtype.ext
    change coord (rationalNormOne F Gd q).val = (fib _).val
    rw [regularNormBaseChangeFibreEquiv_apply, regularNormBaseChangeFixedUnitsVal_principal,
      rationalNormOne_val, divisionAdelicTensorUnitsEquiv_rational, hk, _root_.map_mul]
  rw [divisionNormOneFibreClass, hp, regularNormFixedIdeles_principal]

/-- Every rational point of the fibre has the unit `k δ` for a unit `k` of the fixed
field. -/
theorem exists_divisionRationalUnitsEquiv_eq_fixedUnit_mul (q : RationalGroupPoints F Gd)
    (hq : (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀) :
    ∃ k : Kˣ, divisionRationalUnitsEquiv A q = inc k * δ := by
  refine ⟨(regularTwistedNormFibreEquiv σ δ).symm
    ⟨divisionRationalUnitsEquiv A q, (rationalNormOne_mem_fibre_iff D δ q).mp hq⟩, ?_⟩
  rw [← regularTwistedNormFibreEquiv_apply, Equiv.apply_symm_apply]

/-- The quadratic idèle norm class of every rational point of the fibre is principal. -/
theorem exists_divisionNormOneFibreClass_rationalNormOne_eq_principal
    (q : RationalGroupPoints F Gd)
    (hq : (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀) :
    ∃ k : Kˣ, divisionNormOneFibreClass D δ (rationalNormOne F Gd q) hq =
      QuotientGroup.mk (IdeleGroup.principalIdele K k) := by
  obtain ⟨k, hk⟩ := exists_divisionRationalUnitsEquiv_eq_fixedUnit_mul D δ q hq
  exact ⟨k, divisionNormOneFibreClass_rationalNormOne_eq D δ q hq k hk⟩

/-- Every principal quadratic idèle norm class is the class of a rational point of the
fibre. -/
theorem exists_rationalNormOne_fibreClass_eq_principal (k : Kˣ) :
    ∃ (q : RationalGroupPoints F Gd)
      (hq : (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀),
      divisionNormOneFibreClass D δ (rationalNormOne F Gd q) hq =
        QuotientGroup.mk (IdeleGroup.principalIdele K k) := by
  have hk : divisionRationalUnitsEquiv A
      ((divisionRationalUnitsEquiv (F := F) A).symm (inc k * δ)) = inc k * δ :=
    MulEquiv.apply_symm_apply _ _
  have hq : (s).twistedNorm (coord (rationalNormOne F Gd
      ((divisionRationalUnitsEquiv (F := F) A).symm (inc k * δ))).val) = N₀ := by
    rw [rationalNormOne_mem_fibre_iff, hk]
    exact (regularTwistedNormFibreEquiv σ δ k).property
  exact ⟨_, hq, divisionNormOneFibreClass_rationalNormOne_eq D δ _ hq k hk⟩

/-- Two rational points of the fibre are twisted conjugate under the rational norm-one
points exactly when they have the same quadratic idèle norm class. -/
theorem isTwistedConjugate_rationalNormOne_iff_fibreClass_eq (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (q q' : RationalGroupPoints F Gd)
    (hq : (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀)
    (hq' : (s).twistedNorm (coord (rationalNormOne F Gd q').val) = N₀) :
    IsTwistedConjugate (rationalNormOneSubgroup F Gd) θN (rationalNormOne F Gd q)
        (rationalNormOne F Gd q') ↔
      divisionNormOneFibreClass D δ (rationalNormOne F Gd q) hq =
        divisionNormOneFibreClass D δ (rationalNormOne F Gd q') hq' := by
  constructor
  · rintro ⟨g, -, hg⟩
    exact (divisionNormOneFibreClass_eq_iff D δ hdiv hG _ _ hq hq').mpr ⟨g, hg⟩
  · intro h
    obtain ⟨k, hk⟩ := exists_divisionRationalUnitsEquiv_eq_fixedUnit_mul D δ q hq
    obtain ⟨k', hk'⟩ := exists_divisionRationalUnitsEquiv_eq_fixedUnit_mul D δ q' hq'
    rw [divisionNormOneFibreClass_rationalNormOne_eq D δ q hq k hk,
      divisionNormOneFibreClass_rationalNormOne_eq D δ q' hq' k' hk',
      QuotientGroup.eq_iff_div_mem, ← _root_.map_div,
      principalIdele_mem_quadraticNorm_range_iff] at h
    obtain ⟨a, -, ha⟩ := (isTwistedConjugate_regularNormFibre_iff σ δ k k').mpr h
    refine ⟨rationalNormOne F Gd ((divisionRationalUnitsEquiv A).symm a), ⟨_, rfl⟩, ?_⟩
    apply Subtype.ext
    apply (coord).injective
    rw [← twistedConj_apply, coord_normOne_twistedConj, rationalNormOne_val,
      rationalNormOne_val, rationalNormOne_val, divisionAdelicTensorUnitsEquiv_rational,
      divisionAdelicTensorUnitsEquiv_rational, divisionAdelicTensorUnitsEquiv_rational,
      MulEquiv.apply_symm_apply, hk, hk', ← ha, baseChangeUnit_twistedConj]
    rfl

end RationalFibre

end Langlands.Shimura.HarrisClozel
