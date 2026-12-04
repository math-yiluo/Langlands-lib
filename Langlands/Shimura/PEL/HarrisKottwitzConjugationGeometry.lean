import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.Unitary.SignatureProductTraceForm

/-! # Conjugation of the real orbital data in the Harris charts -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

section Conjugation

variable {B : Type*} [Ring B] [Algebra ℝ B]

/-- Conjugation by the inverse of an algebra unit as a real algebra equivalence. -/
def unitsConjAlgEquiv (u : Bˣ) : B ≃ₐ[ℝ] B where
  toFun x := ((u⁻¹ : Bˣ) : B) * x * u.val
  invFun x := u.val * x * ((u⁻¹ : Bˣ) : B)
  left_inv x := by
    change u.val * (((u⁻¹ : Bˣ) : B) * x * u.val) * ((u⁻¹ : Bˣ) : B) = x
    calc
      _ = (u.val * ((u⁻¹ : Bˣ) : B)) * x * (u.val * ((u⁻¹ : Bˣ) : B)) := by
        simp only [mul_assoc]
      _ = x := by rw [u.mul_inv, one_mul, mul_one]
  right_inv x := by
    change ((u⁻¹ : Bˣ) : B) * (u.val * x * ((u⁻¹ : Bˣ) : B)) * u.val = x
    calc
      _ = (((u⁻¹ : Bˣ) : B) * u.val) * x * (((u⁻¹ : Bˣ) : B) * u.val) := by
        simp only [mul_assoc]
      _ = x := by rw [u.inv_mul, one_mul, mul_one]
  map_add' x y := by simp only [mul_add, add_mul]
  map_mul' x y := by
    change ((u⁻¹ : Bˣ) : B) * (x * y) * u.val =
      (((u⁻¹ : Bˣ) : B) * x * u.val) * (((u⁻¹ : Bˣ) : B) * y * u.val)
    calc
      _ = ((u⁻¹ : Bˣ) : B) * (x * ((u.val * ((u⁻¹ : Bˣ) : B)) * y)) * u.val := by
        rw [u.mul_inv, one_mul]
      _ = _ := by simp only [mul_assoc]
  commutes' r := by
    change ((u⁻¹ : Bˣ) : B) * algebraMap ℝ B r * u.val = algebraMap ℝ B r
    rw [← Algebra.commutes r ((u⁻¹ : Bˣ) : B), mul_assoc, u.inv_mul, mul_one]

@[simp] theorem unitsConjAlgEquiv_apply (u : Bˣ) (x : B) :
    unitsConjAlgEquiv u x = ((u⁻¹ : Bˣ) : B) * x * u.val := rfl

/-- Conjugation by a similitude commutes with the adjoint involution,
including when the real multiplier is negative. -/
theorem involution_unitsConjAlgEquiv (s : AlgebraInvolution ℝ B) (u : Bˣ) (r : ℝˣ)
    (hu : (u : B) * s u.val = algebraMap ℝ B (r : ℝ)) (x : B) :
    s (unitsConjAlgEquiv u x) = unitsConjAlgEquiv u (s x) := by
  let a := Units.map (algebraMap ℝ B).toMonoidHom r
  have hu' : s u.val = ((u⁻¹ : Bˣ) : B) * a.val := by
    change s u.val = ((u⁻¹ : Bˣ) : B) * algebraMap ℝ B (r : ℝ)
    rw [← hu, ← mul_assoc, u.inv_mul, one_mul]
  have hus : s.units u = u⁻¹ * a := Units.ext hu'
  have hs : s ((u⁻¹ : Bˣ) : B) = ((a⁻¹ : Bˣ) : B) * u.val := by
    change (s.units u⁻¹).val = (a⁻¹ * u).val
    rw [s.units_inv, hus, mul_inv_rev, inv_inv]
  have ha : a.val * s x * ((a⁻¹ : Bˣ) : B) = s x := by
    change algebraMap ℝ B (r : ℝ) * s x * ((a⁻¹ : Bˣ) : B) = s x
    rw [Algebra.commutes (r : ℝ) (s x), mul_assoc]
    change s x * (a.val * ((a⁻¹ : Bˣ) : B)) = _
    rw [a.mul_inv, mul_one]
  rw [unitsConjAlgEquiv_apply, unitsConjAlgEquiv_apply, s.apply_mul, s.apply_mul, hu', hs]
  calc
    _ = ((u⁻¹ : Bˣ) : B) * (a.val * s x * ((a⁻¹ : Bˣ) : B)) * u.val := by
      simp only [mul_assoc]
    _ = _ := by rw [ha]

/-- The skew-adjoint commutant is carried onto the skew-adjoint commutant of
the conjugate. -/
theorem map_skewCommutant_unitsConjAlgEquiv (s : AlgebraInvolution ℝ B) (u : Bˣ) (r : ℝˣ)
    (hu : (u : B) * s u.val = algebraMap ℝ B (r : ℝ)) (y : B) :
    (skewCommutant s y).map (unitsConjAlgEquiv u).toLinearMap =
      skewCommutant s (unitsConjAlgEquiv u y) := by
  let e := unitsConjAlgEquiv u
  have hskew (x : B) : s (e x) = e (s x) := involution_unitsConjAlgEquiv s u r hu x
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change s x = -x ∧ Commute x y at hx
    change s (e x) = -(e x) ∧ Commute (e x) (e y)
    exact ⟨by rw [hskew, hx.1, map_neg], hx.2.map e⟩
  · intro hz
    change s z = -z ∧ Commute z (e y) at hz
    let x := e.symm z
    have hx : e x = z := e.apply_symm_apply z
    refine ⟨x, ?_, hx⟩
    change s x = -x ∧ Commute x y
    constructor
    · apply e.injective
      rw [← hskew, map_neg, hx, hz.1]
    · change x * y = y * x
      apply e.injective
      simp only [map_mul, hx, hz.2.eq]

end Conjugation

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished

/-- The placewise invertible matrix of a Harris point. -/
def pointMatrixUnit (x : G) : Mˣ := (MulEquiv.prodUnits (realPointMatrixUnit D C x)).1

@[simp] theorem pointMatrixUnit_val (x : G) :
    (pointMatrixUnit D C x : M) = pointMatrices D C x := rfl

omit C in
/-- The stable conjugacy relation contains real conjugacy. -/
theorem isStablyConjugate_of_isConj {γ δ : G} (h : IsConj γ δ) : IsStablyConjugate D γ δ :=
  (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)).map_isConj h

private theorem pointMatrices_inv (x : G) :
    pointMatrices D C x⁻¹ = (((pointMatrixUnit D C x)⁻¹ : Mˣ) : M) := by
  have h := map_inv (realPointMatrixUnit D C) x
  exact congrArg (fun u : (M × ℝ)ˣ => u.val.1) h

/-- Conjugation in the actual real point group is the corresponding matrix
conjugation at every real place. -/
theorem pointMatrices_conj (x y : G) :
    pointMatrices D C (x⁻¹ * y * x) =
      unitsConjAlgEquiv (pointMatrixUnit D C x) (pointMatrices D C y) := by
  rw [pointMatrices_mul, pointMatrices_mul, pointMatrices_inv, unitsConjAlgEquiv_apply,
    pointMatrixUnit_val]

/-- Matrix conjugation induced by a real similitude transports the actual
skew-adjoint centralizer space. -/
theorem map_skewCommutant_pointMatrices_conj (x y : G) :
    (skewCommutant s (pointMatrices D C y)).map
        (unitsConjAlgEquiv (pointMatrixUnit D C x)).toLinearMap =
      skewCommutant s (pointMatrices D C (x⁻¹ * y * x)) := by
  rw [pointMatrices_conj]
  exact map_skewCommutant_unitsConjAlgEquiv s _ (multiplier σ x)
    (pointMatrices_similitude D C x) _

omit C in
/-- The positive scale is unchanged by conjugation. -/
theorem scale_conj (x y : G) : scale σ (x⁻¹ * y * x) = scale σ y := by
  have h : multiplier σ (x⁻¹ * y * x) = multiplier σ y := by
    rw [map_mul, map_mul, map_inv]
    exact (inv_mul_cancel_comm (multiplier σ x) (multiplier σ y))
  apply Units.ext
  change Real.sqrt |(multiplier σ (x⁻¹ * y * x) : ℝ)| = Real.sqrt |(multiplier σ y : ℝ)|
  rw [h]

omit C in
/-- Normalization commutes with conjugation by an element of the section. -/
theorem normalized_conj (x : G₁) (y : G) :
    normalized σ (x.val⁻¹ * y * x.val) = x⁻¹ * normalized σ y * x := by
  apply Subtype.ext
  let z := scalarPoint σ (scale σ y)
  change (scalarPoint σ (scale σ (x.val⁻¹ * y * x.val)))⁻¹ * (x.val⁻¹ * y * x.val) =
    x.val⁻¹ * (z⁻¹ * y) * x.val
  rw [scale_conj D]
  change z⁻¹ * (x.val⁻¹ * y * x.val) = x.val⁻¹ * (z⁻¹ * y) * x.val
  have h : Commute x.val⁻¹ z := Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ y)).property _
  calc
    _ = (z⁻¹ * x.val⁻¹) * y * x.val := by simp only [mul_assoc]
    _ = _ := by
      rw [h.inv_right.eq.symm]
      simp only [mul_assoc]

omit C in
/-- A real conjugacy can be realized by a conjugating element on the
norm-one section. -/
theorem exists_normOne_conjugator {y y' : G} (h : IsConj y y') :
    ∃ x : G₁, y' = x.val⁻¹ * y * x.val := by
  obtain ⟨k, hk⟩ := isConj_iff.mp h
  let x := normalized σ k
  let z := scalarPoint σ (scale σ k)
  have hk' : z * x.val = k := scalarPoint_mul_normalized σ k
  have hc : Commute (x.val * y * x.val⁻¹) z :=
    Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ k)).property _
  refine ⟨x⁻¹, ?_⟩
  change y' = x.val⁻¹⁻¹ * y * x.val⁻¹
  rw [inv_inv, ← hk, ← hk', mul_inv_rev]
  calc
    _ = z * (x.val * y * x.val⁻¹) * z⁻¹ := by simp only [mul_assoc]
    _ = _ := by rw [← hc.eq, mul_assoc, mul_inv_cancel, mul_one]

end Langlands.Shimura.KottwitzReal
