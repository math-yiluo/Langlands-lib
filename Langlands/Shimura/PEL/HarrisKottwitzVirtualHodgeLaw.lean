import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormDescent
import Langlands.Shimura.PEL.HarrisKottwitzVirtualNormConjugator

/-! # Transformation of the Hodge pairing under twisted Frobenius -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal
open AlgebraInvolution hiding map_mul

theorem VirtualWitt.FormLaw.map {J L V : Type} [Field J] [Field L]
    {σ : J ≃+* J} {Φ : V → V} {r : ℕ} {m μ : J} {B : V → V → J}
    (h : VirtualWitt.FormLaw σ Φ r m μ B) (i : J →+* L) (τ : L ≃+* L)
    (he : ∀ a, i (σ a) = τ (i a)) :
    VirtualWitt.FormLaw τ Φ r (i m) (i μ) (fun x y => i (B x y)) := by
  constructor
  · intro x y
    rw [← map_mul, h.step, he]
  · intro x y
    rw [← map_mul, h.period]

namespace KottwitzTriple
variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {p : ℕ} [Fact p.Prime] {r : ℕ}
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "R" => D.rationalInvolution
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "N" => t.norm (τ) r
local notation "μ" => (((R).multiplier t.rational).val : J)
local notation "ν" => Points.multiplier (R) J

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem matching_norm_multiplier (hm : t.HasMatchingNorm (τ) r (U.embedding.restrictScalars ℚ)) :
    (ν (N)).val = μ := by
  let j := U.embedding.restrictScalars ℚ
  have h : IsConj ((R).pointsMap j ((R).diagonalPoints J t.rational))
      ((R).pointsMap j (N)) := by rw [pointsMap_diagonalPoints]; exact hm
  have he := (Points.multiplier (R) (PadicAlgCl p)).map_isConj h
  rw [isConj_iff_eq, pointsMap_multiplier, pointsMap_multiplier] at he
  have hd := congrArg Units.val (Units.map_injective j.injective he)
  rw [diagonalPoints_multiplier] at hd
  exact hd.symm

omit [IsScalarTower ℚ K A] in
theorem hodge_similitude (a : (R).Points J) (x y : V) :
    H (x * a.val.1.val) (y * a.val.1.val) = (ν a).val * H x y := by
  have ha := (((R).baseChange J).mem_similitudes_iff a.val).mp a.property
  rw [D.harrisHodgePELFormBaseChange_right C J, mul_assoc, ha,
    ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

omit [IsScalarTower ℚ K A] in
theorem hodge_coefficients (x y : V) :
    H (changeCoefficients (τ).toAlgHom x) (changeCoefficients (τ).toAlgHom y) =
      U.frobenius (H x y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b y =>
      rw [changeCoefficients_tmul, changeCoefficients_tmul,
        D.harrisHodgePELFormBaseChange_tmul, D.harrisHodgePELFormBaseChange_tmul,
        map_mul, map_mul, show U.frobenius (algebraMap ℚ J (D.harrisHodgePELForm C x y)) = algebraMap ℚ J (D.harrisHodgePELForm C x y) from
          (τ).commutes (D.harrisHodgePELForm C x y)]
      rfl

/-- The transformation law with the multiplier at one step and the rational
multiplier at the given period. -/
def HasHodgeLaw : Prop :=
  VirtualWitt.FormLaw U.frobenius.toRingEquiv (virtualPhi U t.delta) r (ν t.delta).val μ
    (fun x y => H x y)

theorem hodge_law (hm : t.HasMatchingNorm (τ) r (U.embedding.restrictScalars ℚ)) :
    HasHodgeLaw C U t := by
  constructor
  · intro x y
    change _ = U.frobenius (H x y)
    rw [← hodge_similitude C U, ← hodge_coefficients C U]
    unfold virtualPhi
    change H (_ * t.delta.val.1.inv * t.delta.val.1.val)
      (_ * t.delta.val.1.inv * t.delta.val.1.val) = _
    rw [mul_assoc, mul_assoc, t.delta.val.1.inv_val, mul_one, mul_one]
  · intro x y
    rw [← matching_norm_multiplier U t hm, ← hodge_similitude C U,
      (virtualLatticeNorm D U t).1 x, (virtualLatticeNorm D U t).1 y]

end KottwitzTriple
end Langlands.Shimura.PEL.KottwitzPointCount
