import Langlands.Shimura.Unitary.HarrisClozelRegularNormSignLocal
import Langlands.Shimura.Unitary.HarrisClozelNormOneInvolution

/-! # The real sign translation on the norm-one division group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open NumberField
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.ClassFieldTheory.Global Langlands.Global Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.Shimura.AlgebraInvolution Langlands.TraceFormula
open Langlands.Global.AdelicGroupPoints

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]

section Coordinates

variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)

/-- Adelically, the division group over the CM field is the unit group of the
division algebra extended from the totally real field to its adeles. -/
def divisionAdelicTensorUnitsEquiv :
    AdelicGroupPoints F Gd ≃* (Adeles E ⊗[E] A)ˣ :=
  (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
    (CommAlgCat.of F (Adeles F))).trans
      (Units.mapEquiv (divisionTensorAdelesEquiv E F A).symm.toRingEquiv.toMulEquiv)

/-- In the real-base tensor coordinates the adelic twist is the extended
inverse involution. -/
theorem divisionAdelicTensorUnitsEquiv_involution (x : AdelicGroupPoints F Gd) :
    divisionAdelicTensorUnitsEquiv (divisionAdelicInvolution D x) =
      (D.involution.baseChange (Adeles E)).inverseUnits (divisionAdelicTensorUnitsEquiv x) :=
  divisionAdelicTensorUnitsEquiv.apply_symm_apply _

end Coordinates

section Sign

variable [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] {n : ℕ}
  (D : CentralSimpleUnitaryData E F A n) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "σ" => D.toSecondKindInvolution
local notation "s" => D.involution.baseChange (Adeles E)
local notation "L" => regularNormFixedField σ δ
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "θ" => MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "e" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

private local instance : FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite σ δ
private local instance : NumberField L := NumberField.of_module_finite E _

variable (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
private theorem regularNormSignParameter_mul_self :
    regularNormSignParameter σ δ w * regularNormSignParameter σ δ w = 1 := by
  let f := (regularNormFixedIdeles σ δ).symm.toMonoidHom.comp (IdeleGroup.infinitePlaceIdele w)
  change f (-1) * f (-1) = 1
  rw [← _root_.map_mul, neg_mul_neg, one_mul, _root_.map_one]

/-- The sign parameter maps into the actual adelic norm-one subgroup. Every
character norm is positive and the image of the sign parameter squares to one. -/
def divisionRegularNormSignUnit : Nd := by
  let f := (e).symm.toMonoidHom.comp (regularNormBaseChangeFixedUnitsVal σ δ (Adeles E))
  refine ⟨f (regularNormSignParameter σ δ w), (mem_normOneSubgroup F Gd _).2 ?_⟩
  intro χ
  have h : (characterNorm F Gd χ (f (regularNormSignParameter σ δ w))) ^ 2 = 1 := by
    rw [pow_two, ← _root_.map_mul, ← _root_.map_mul,
      regularNormSignParameter_mul_self D δ w, _root_.map_one, _root_.map_one]
  apply Units.ext
  exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (2 : ℕ) ≠ 0)).mp
    (congrArg Units.val h)

@[simp] theorem divisionRegularNormSignUnit_tensor :
    e (divisionRegularNormSignUnit D δ w).val =
      regularNormBaseChangeFixedUnitsVal σ δ (Adeles E) (regularNormSignParameter σ δ w) :=
  (e).apply_symm_apply _

/-- Multiplication by the sign on the norm-one group leaves all completions
of the real base field other than the chosen one unchanged. -/
theorem divisionRegularNormSignUnit_mul_evaluate (v : Place E)
    (hv : v ≠ Sum.inl (infinitePlaceBelow (K := E) w)) (x : Nd) :
    changeCoefficients (A := A) (adeleProjection E v)
      ((e ((divisionRegularNormSignUnit D δ w * x : Nd).val)).val) =
    changeCoefficients (A := A) (adeleProjection E v) ((e x.val).val) := by
  rw [Subgroup.coe_mul, _root_.map_mul, divisionRegularNormSignUnit_tensor]
  exact regularNormSignParameter_evaluate_mul σ δ w v hv (e x.val)

/-- Sign translation preserves the twisted norm of every point in the
regular norm fibre of the rational element. -/
theorem divisionRegularNormSignUnit_mul_twistedNorm (x : Nd)
    (hx : (s).twistedNorm (e x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    (s).twistedNorm (e (divisionRegularNormSignUnit D δ w * x : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) δ) := by
  let g := regularNormBaseChangeFibreEquiv σ δ (Adeles E)
  obtain ⟨k, hk⟩ := g.surjective ⟨e x.val, hx⟩
  have ht :
      regularNormBaseChangeFixedUnitsVal σ δ (Adeles E) k * baseChangeUnit (Adeles E) δ =
        e x.val := congrArg Subtype.val hk
  have hp := (g (regularNormSignParameter σ δ w * k)).property
  change (s).twistedNorm (regularNormBaseChangeFixedUnitsVal σ δ (Adeles E)
      (regularNormSignParameter σ δ w * k) * baseChangeUnit (Adeles E) δ) = _ at hp
  rw [_root_.map_mul, mul_assoc, ht] at hp
  rwa [Subgroup.coe_mul, _root_.map_mul, divisionRegularNormSignUnit_tensor]

omit [Algebra.IsCentral F A] in
private theorem mem_divisionNormOneTwistedCentralizer (x z : Nd) :
    z ∈ twistedCentralizer θ x ↔ e z.val ∈ twistedCentralizer (s).inverseUnits (e x.val) := by
  rw [mem_twistedCentralizer, mem_twistedCentralizer]
  have ht : e (θ z).val = (s).inverseUnits (e z.val) :=
    divisionAdelicTensorUnitsEquiv_involution D z.val
  rw [← ht, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, (e).injective.eq_iff]
  exact Subtype.val_injective.eq_iff.symm

/-- The norm-one twisted centralizer is constant as an embedded subgroup
along the real sign translation. -/
theorem divisionRegularNormSignUnit_mul_twistedCentralizer (x : Nd)
    (hx : (s).twistedNorm (e x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    twistedCentralizer θ (divisionRegularNormSignUnit D δ w * x) = twistedCentralizer θ x := by
  have hy := divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx
  have ht := (twistedCentralizer_eq_of_sameRegularNorm_baseChange σ δ (Adeles E) _ hy).trans
    (twistedCentralizer_eq_of_sameRegularNorm_baseChange σ δ (Adeles E) _ hx).symm
  ext z
  rw [mem_divisionNormOneTwistedCentralizer, ht, ← mem_divisionNormOneTwistedCentralizer]

end Sign

end Langlands.Shimura.HarrisClozel
