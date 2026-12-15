import Langlands.Shimura.PEL.HarrisEllipticDiagonalization
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.Unitary.RealReflex

/-! # A positive complex structure in the real regular centralizer -/
noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace VirtualForms
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (γ : D.rationalInvolution.similitudes)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open scoped Classical
open KottwitzReal Matrix
local notation "σ" => D.rationalInvolution
local notation "G" => (σ).diagonalPoints ℝ γ
local notation "g" => ((D.rationalInvolution.underlyingUnit γ) : A)
local notation "S" => D.similitudeSubfield γ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "j" => inclusion D γ ℝ
local notation "J₀" => (D.realPositiveKottwitzHom C).val.hom Complex.I
local notation "I" => (E →+* ℝ)
local notation "r" τ:max => (if τ = C.distinguished then n - 1 else n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "e" => D.realMatrixEquiv C

/-- A complex structure in the generated field, with a unitary intertwiner
from the Hodge complex structure on the full algebra. -/
structure RealHodgeFrame where
  J : ℝ ⊗[ℚ] S
  sq : J ^ 2 = -1
  u : Bˣ
  unitary : u.val * (σ).baseChange ℝ u.val = 1
  intertwines : j J * u.val = u.val * J₀

omit [IsScalarTower ℚ K A] in
theorem realHodge_diagonal (τ : I) :
    e J₀ τ = diagonal fun i : Fin n => if i.val < r τ then Complex.I else -Complex.I := by
  have h : e J₀ τ = correctedComplexHom n (r τ) (star Complex.I) :=
    C.realComplexHom_matrix D.totallyRealBasis (star Complex.I) τ
  rw [h, correctedComplexHom_apply]
  simp only [Complex.star_def, Complex.conj_I, map_neg, neg_neg]

private theorem exists_unitary_conjugator (hreg : IsRegularRational D γ)
    (hell : IsElliptic D γ) :
    ∃ u : Bˣ, u.val * (σ).baseChange ℝ u.val = 1 ∧
      Commute (u.val * J₀ * (↑u⁻¹ : B)) (1 ⊗ₜ[ℚ] g) := by
  have hs := ((KottwitzGlobal.rationalRegularityInCharts D γ hreg).1 C).isSemisimple
  have he := spectralEllipticity_of_isElliptic D C γ hell
  let c := KottwitzReal.multiplier σ G
  have hframe (τ : I) := signatureEllipticStandardFrame (n := n) (r τ)
    (by split_ifs <;> omega) (pointMatrices D C G τ) c c.ne_zero
      (congrFun (pointMatrices_similitude D C G) τ) (hs τ) (he τ)
  choose U d hU hd using hframe
  let v : (I → Mat)ˣ := MulEquiv.piUnits.symm fun τ => (U τ).val
  let u : Bˣ := Units.map (e).symm.toMonoidHom v
  have hu : e u.val = v.val := (e).apply_symm_apply _
  refine ⟨u, ?_, ?_⟩
  · apply (e).injective
    rw [map_mul, D.realMatrixEquiv_involution C, hu, map_one]
    exact funext fun τ =>
      ((signatureAdjoint n (r τ)).mem_unitary_iff (U τ).val).mp (U τ).property
  · let Δ := fun τ => diagonal (d τ)
    have hΔ : (1 ⊗ₜ[ℚ] g) * u.val = u.val * (e).symm Δ := by
      apply (e).injective
      rw [map_mul, map_mul, hu, AlgEquiv.apply_symm_apply]
      exact funext hU
    have hj : J₀ * (e).symm Δ = (e).symm Δ * J₀ := by
      apply (e).injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      funext τ
      simp only [Pi.mul_apply, realHodge_diagonal, Δ, diagonal_mul_diagonal]
      simp only [mul_comm]
    show _ * _ = _ * _
    apply u.isUnit.mul_right_cancel
    rw [mul_assoc, hΔ, ← mul_assoc, Units.inv_mul_cancel_right,
      mul_assoc (1 ⊗ₜ[ℚ] g), Units.inv_mul_cancel_right, ← mul_assoc, hΔ,
      mul_assoc, mul_assoc, hj]

open private lift_commuting_unit from Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer

omit [IsScalarTower E K A] in
theorem inclusion_real_injective (hD : D.IsDivision) (hreg : IsRegularRational D γ) :
    Function.Injective (j) :=
  (lift_commuting_unit D γ hD ℝ hreg 1 (Commute.one_left _)).1

theorem nonempty_realHodgeFrame (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (hell : IsElliptic D γ) : Nonempty (RealHodgeFrame D γ C) := by
  obtain ⟨u, hu, hcomm⟩ := exists_unitary_conjugator D γ C hreg hell
  let z : Bˣ := ⟨J₀, -J₀, by rw [mul_neg, ← map_mul, Complex.I_mul_I, map_neg, map_one, neg_neg],
    by rw [neg_mul, ← map_mul, Complex.I_mul_I, map_neg, map_one, neg_neg]⟩
  obtain ⟨hinj, w, hw⟩ := lift_commuting_unit D γ hD ℝ hreg (u * z * u⁻¹) hcomm
  change j w.val = u.val * J₀ * (↑u⁻¹ : B) at hw
  refine ⟨w.val, ?_, u, hu, by rw [hw, Units.inv_mul_cancel_right]⟩
  apply hinj
  rw [map_pow, hw, sq, mul_assoc, ← mul_assoc (↑u⁻¹ : B), ← mul_assoc (↑u⁻¹ : B),
    Units.inv_mul, one_mul, ← mul_assoc, mul_assoc u.val, ← map_mul, Complex.I_mul_I,
    map_neg, map_one, mul_neg, mul_one, neg_mul, Units.mul_inv, map_neg, map_one]

theorem RealHodgeFrame.positive (F : RealHodgeFrame D γ C) (x : B) (hx : x ≠ 0) :
    0 < D.harrisHodgePELFormBaseChange C ℝ x (x * j F.J) := by
  have hp := D.harrisHodgePELPolarizationForm_pos C (x * F.u.val)
    (fun h => hx (F.u.isUnit.mul_left_eq_zero.mp h))
  rw [D.harrisHodgePELPolarizationForm_apply, D.kottwitzPELHom_apply, mul_assoc,
    ← F.intertwines, D.harrisHodgePELFormBaseChange_right, mul_assoc, mul_assoc,
    F.unitary, mul_one] at hp
  exact hp

theorem RealHodgeFrame.det (F : RealHodgeFrame D γ C) (hΦ : IsCMSection E K Φ) (τ : I) :
    (e (j F.J) τ).det = (-Complex.I) ^ n * (-1 : ℂ) ^ C.hodgeFunction (Φ τ) := by
  have hu : (e F.u.val τ).det ≠ 0 := by
    have h := congrArg (fun x : B => (e x τ).det) F.u.val_inv
    simp only [map_mul, Pi.mul_apply, det_mul, map_one, Pi.one_apply, det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have he := congrArg (fun x : B => (e x τ).det) F.intertwines
  simp only [map_mul, Pi.mul_apply, det_mul] at he
  rw [mul_comm (e F.u.val τ).det] at he
  rw [mul_right_cancel₀ hu he, realHodge_diagonal, Matrix.det_diagonal,
    C.hodgeFunction_apply, realPlaceBelow_of_isCMSection E hΦ, ite_eq_left rfl]
  have hr : r τ ≤ n := by split_ifs <;> omega
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => i.val < r τ)
  rw [Fin.card_filter_val_lt, min_eq_right hr, Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Fin.card_filter_val_lt,
    min_eq_right hr, show (-Complex.I) ^ n = _ from (congrArg (fun m : ℕ => (-Complex.I) ^ m) h).symm, pow_add,
    mul_right_comm, ← mul_pow, mul_neg, mul_one, neg_neg]

end VirtualForms
end Langlands.Shimura.PEL.KottwitzPointCount
