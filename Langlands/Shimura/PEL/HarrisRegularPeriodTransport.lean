import Langlands.Shimura.PEL.HarrisRegularPeriod
import Langlands.Shimura.PEL.RegularHodgeIntertwiner

/-! # Rational change of basis of regular Harris periods -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open Global

local notation "σ" => D.rationalInvolution
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints

/-- Conjugate the actual complex homomorphism on a real algebra by a unit. -/
def conjugateRegularComplexHom {M : Type*} [Ring M] [Algebra ℝ M]
    (g : Mˣ) (h : ℂ →ₐ[ℝ] M) : ℂ →ₐ[ℝ] M where
  toFun z := (g : M) * h z * (↑g⁻¹ : M)
  map_one' := by rw [map_one, mul_one, Units.mul_inv]
  map_zero' := by rw [map_zero, mul_zero, zero_mul]
  map_add' z w := by rw [map_add, mul_add, add_mul]
  map_mul' z w := by simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]
  commutes' r := by
    rw [h.commutes, ← Algebra.commutes r (g : M), mul_assoc, Units.mul_inv, mul_one]

@[simp] theorem conjugateRegularComplexHom_mul {M : Type*} [Ring M] [Algebra ℝ M]
    (g : Mˣ) (h : ℂ →ₐ[ℝ] M) (z : ℂ) :
    conjugateRegularComplexHom g h z * (g : M) = (g : M) * h z := by
  change (g : M) * h z * (↑g⁻¹ : M) * (g : M) = _
  simp only [mul_assoc, Units.inv_mul, mul_one]

private def extendScalarUnit (R : Type) [CommRing R] [Algebra ℚ R] : ℚˣ →* Rˣ :=
  Units.map (algebraMap ℚ R).toMonoidHom

private theorem regularUnitDiagonal_congruence (R : Type) [CommRing R] [Algebra ℚ R]
    (s t g : Aˣ) (c : ℚˣ) (h : g * s * (σ).units g = t * AlgebraInvolution.scalarUnits c) :
    regularUnitDiagonal R g * regularUnitDiagonal R s * ((σ).baseChange R).units (regularUnitDiagonal R g) =
      regularUnitDiagonal R t * AlgebraInvolution.scalarUnits (extendScalarUnit R c) := by
  let e : A →ₐ[ℚ] R ⊗[ℚ] A := Algebra.TensorProduct.includeRight
  apply Units.ext
  change e (g : A) * e (s : A) * ((σ).baseChange R) (e (g : A)) =
    e (t : A) * algebraMap R (R ⊗[ℚ] A) (algebraMap ℚ R (c : ℚ))
  have he : ((σ).baseChange R) (e (g : A)) = e (σ (g : A)) := by simp [e]
  rw [he]
  calc
    _ = e ((g : A) * (s : A) * σ (g : A)) := by rw [map_mul, map_mul]
    _ = e ((t : A) * algebraMap ℚ A (c : ℚ)) := congrArg e (congrArg Units.val h)
    _ = _ := by rw [map_mul, e.commutes, IsScalarTower.algebraMap_apply ℚ R (R ⊗[ℚ] A)]

/-- Real congruence of form units gives the pullback equation on the
original trace pairings. -/
theorem harrisRealTwist_congruenceReal (s t : Aˣ) (q : Bˣ) (c : ℝˣ)
    (h : q * regularUnitDiagonal ℝ s * ((σ).baseChange ℝ).units q =
      regularUnitDiagonal ℝ t * AlgebraInvolution.scalarUnits c) (x y : B) :
    harrisRealTwist D C s (x * (q : B)) (y * (q : B)) =
      (c : ℝ) * harrisRealTwist D C t x y := by
  let ψ := D.harrisHodgePELFormBaseChange C ℝ
  have he := congrArg Units.val h
  change (q : B) * (regularUnitDiagonal ℝ s : B) * ((σ).baseChange ℝ) (q : B) =
    (regularUnitDiagonal ℝ t : B) * algebraMap ℝ B (c : ℝ) at he
  change ψ ((x * (q : B)) * (regularUnitDiagonal ℝ s : B)) (y * (q : B)) = _
  have hq : ψ ((x * (q : B)) * (regularUnitDiagonal ℝ s : B)) (y * (q : B)) =
      ψ ((x * (q : B)) * (regularUnitDiagonal ℝ s : B) * ((σ).baseChange ℝ) (q : B)) y := by
    rw [D.harrisHodgePELFormBaseChange_right C ℝ (((σ).baseChange ℝ) (q : B))
      ((x * (q : B)) * (regularUnitDiagonal ℝ s : B)) y, AlgebraInvolution.apply_apply]
  rw [hq, mul_assoc x, mul_assoc x, he,
    ← mul_assoc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, LinearMap.smul_apply]
  rfl

/-- A positive real congruence transports the complex structure,
polarization condition and determinant to the new reference form. -/
def transportRegularHarrisHodgeReal {s t : Aˣ} (H : HarrisRegularHodge D C s)
    (q : Bˣ) (c : ℝˣ) (hc : 0 < (c : ℝ))
    (he : q * regularUnitDiagonal ℝ s * ((σ).baseChange ℝ).units q =
      regularUnitDiagonal ℝ t * AlgebraInvolution.scalarUnits c) : HarrisRegularHodge D C t := by
  let h := conjugateRegularComplexHom q H.hom
  have hm (x : B) : x * h Complex.I * (q : B) = x * (q : B) * H.hom Complex.I := by
    rw [mul_assoc, conjugateRegularComplexHom_mul, mul_assoc]
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x y
    apply mul_left_cancel₀ hc.ne'
    rw [← harrisRealTwist_congruenceReal D C s t q c he,
      ← harrisRealTwist_congruenceReal D C s t q c he, hm, hm]
    exact H.bilinear _ _
  · intro x hx
    have hxq : x * (q : B) ≠ 0 := by
      intro hz
      apply hx
      have h0 := congrArg (fun y : B => y * (↑q⁻¹ : B)) hz
      simpa only [Units.mul_inv_cancel_right, zero_mul] using h0
    have hp := H.positive (x * (q : B)) hxq
    rw [← hm, harrisRealTwist_congruenceReal D C s t q c he] at hp
    exact pos_of_mul_pos_right hp hc.le
  · intro a
    rw [RegularHodge.charpoly_eq_of_rightUnit h H.hom q (conjugateRegularComplexHom_mul q H.hom Complex.I)]
    exact H.determinant a

/-- A positive rational congruence gives the same transport after extending
scalars to the real numbers. -/
def transportRegularHarrisHodge {s t : Aˣ} (H : HarrisRegularHodge D C s)
    (g : Aˣ) (c : ℚˣ) (hc : 0 < (c : ℚ))
    (he : g * s * (σ).units g = t * AlgebraInvolution.scalarUnits c) : HarrisRegularHodge D C t :=
  transportRegularHarrisHodgeReal D C H (regularUnitDiagonal ℝ g) (extendScalarUnit ℝ c)
    (by change 0 < ((c : ℚ) : ℝ); exact_mod_cast hc)
    (regularUnitDiagonal_congruence D ℝ s t g c he)

namespace HarrisRegularPeriod

local notation "X" => HarrisRegularPeriod D C

/-- Transport the finite frame and Hodge structure with the same positive
rational change of basis. -/
def transport (x : X) (t : LocallyStandardRegularForm σ) (g : Aˣ) (c : ℚˣ)
    (hc : 0 < (c : ℚ))
    (he : g * x.form.unit * (σ).units g = t.unit * AlgebraInvolution.scalarUnits c) : X where
  form := t
  hodge := transportRegularHarrisHodge D C x.hodge g c hc he
  frame := x.frame * (regularUnitDiagonal Af g)⁻¹
  frame_similitude := by
    obtain ⟨a, ha⟩ := x.frame_similitude
    let q := regularUnitDiagonal Af g
    let d := extendScalarUnit Af c
    let s := regularUnitDiagonal Af x.form.unit
    let t' := regularUnitDiagonal Af t.unit
    let σf := (σ).baseChange Af
    have h : q * s * σf.units q = t' * AlgebraInvolution.scalarUnits d :=
      regularUnitDiagonal_congruence D Af x.form.unit t.unit g c he
    have ht : q⁻¹ * t' * σf.units q⁻¹ = s * AlgebraInvolution.scalarUnits d⁻¹ := by
      rw [map_inv]
      apply eq_mul_inv_iff_mul_eq.mpr
      calc
        _ = (q⁻¹ * t') * (σf.units q⁻¹ * AlgebraInvolution.scalarUnits d) := mul_assoc _ _ _
        _ = q⁻¹ * (t' * AlgebraInvolution.scalarUnits d) * σf.units q⁻¹ := by
          rw [← (AlgebraInvolution.scalarUnits_commute d (σf.units q⁻¹)).eq]
          simp only [mul_assoc]
        _ = _ := by rw [← h, σf.units_inv]; group
    refine ⟨a * d⁻¹, ?_⟩
    change (x.frame * q⁻¹) * t' * σf.units (x.frame * q⁻¹) = _
    rw [σf.units_mul]
    calc
      _ = x.frame * (q⁻¹ * t' * σf.units q⁻¹) * σf.units x.frame := by simp only [mul_assoc]
      _ = (x.frame * s * σf.units x.frame) * AlgebraInvolution.scalarUnits d⁻¹ := by
        rw [ht]
        simp only [mul_assoc, (AlgebraInvolution.scalarUnits_commute d⁻¹ (σf.units x.frame)).eq]
      _ = _ := by rw [ha, map_mul]

/-- Rational transport represents the same class at every original level. -/
theorem classOf_transport (K : Subgroup Gf) (x : X) (t : LocallyStandardRegularForm σ)
    (g : Aˣ) (c : ℚˣ) (hc : 0 < (c : ℚ))
    (he : g * x.form.unit * (σ).units g = t.unit * AlgebraInvolution.scalarUnits c) :
    classOf D C K (transport D C x t g c hc he) = classOf D C K x := by
  symm
  apply (classOf_eq_iff D C K _ _).mpr
  refine ⟨g, c, 1, hc, K.one_mem, he, rfl, ?_⟩
  change x.frame * (regularUnitDiagonal Af g)⁻¹ =
    ((σ).baseChange Af).underlyingUnit 1 * x.frame * (regularUnitDiagonal Af g)⁻¹
  rw [map_one, one_mul]

end HarrisRegularPeriod
end Langlands.Shimura.PEL
