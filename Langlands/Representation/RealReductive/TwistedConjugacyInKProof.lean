import Langlands.Representation.RealReductive.TwistedConjugacyInKStatement
import Langlands.Shimura.Unitary.DefinitePositivity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Group

/-! # Twisted conjugacy in the compact unitary group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => ComplexGroup n

private theorem matrixOf_injective : Function.Injective (matrixOf (n := n)) := by
  intro a b h
  apply Units.ext
  funext i
  cases i
  exact h

/-- The compact involution is conjugate transposition in the matrix algebra. -/
theorem compactInvolution_apply_eq_star (X : MatrixAlgebra n) :
    compactInvolution n X = star X := by
  funext i
  change signatureAdjoint n n (X i) = star (X i)
  exact signatureAdjoint_self_apply n _

/-- The compact unitary group consists of the units whose adjoint is their inverse. -/
theorem mem_compactUnitary_iff_star (g : G) :
    g ∈ (compactInvolution n).unitary ↔ star g = g⁻¹ := by
  rw [AlgebraInvolution.mem_unitary_iff, compactInvolution_apply_eq_star]
  constructor
  · intro h
    have he : g * star g = 1 := Units.ext h
    exact (mul_eq_one_iff_inv_eq.mp he).symm
  · intro h
    exact congrArg Units.val (show g * star g = 1 by rw [h, mul_inv_cancel])

/-- A Hermitian matrix furnishing a unital adjoint involution gives a self-adjoint unit
whose square is one. -/
theorem exists_hermitian_twist_unit (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (J : M) (hJ : star J = J) (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) :
    ∃ j : G, matrixOf j = J ∧ star j = j ∧ j * j = 1 := by
  have hJJ : J * J = 1 := by simpa using (hσ 1).symm
  let j : G := ⟨fun _ => J, fun _ => J, funext fun _ => hJJ, funext fun _ => hJJ⟩
  exact ⟨j, rfl, matrixOf_injective hJ, matrixOf_injective hJJ⟩

/-- The twist on units is conjugation of the inverse adjoint by the Hermitian twist unit. -/
theorem inverseUnits_eq_twist_star (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    {J : M} (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    {j : G} (hj : matrixOf j = J) (x : G) :
    σ.inverseUnits x = j * star x⁻¹ * j := by
  apply matrixOf_injective
  change σ (↑x⁻¹ : MatrixAlgebra n) () = matrixOf j * star (matrixOf x⁻¹) * matrixOf j
  rw [hσ, hj]
  rfl

/-- Right translation by the Hermitian twist unit turns twisted conjugation into
matrix congruence by the inverse of the conjugating element. -/
theorem twistedConj_mul_hermitian_twist_unit (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    {J : M} (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    {j : G} (hj : matrixOf j = J) (hj_sq : j * j = 1) (x t : G) :
    (x⁻¹ * t * σ.inverseUnits x) * j = x⁻¹ * (t * j) * star x⁻¹ := by
  rw [inverseUnits_eq_twist_star σ hσ hj]
  calc
    _ = (x⁻¹ * (t * j) * star x⁻¹) * (j * j) := by group
    _ = _ := by rw [hj_sq, mul_one]

private theorem exists_unitary_congruence (u v y : G)
    (hu : star u = u⁻¹) (hv : star v = v⁻¹) (h : y * u * star y = v) :
    ∃ k : G, star k = k⁻¹ ∧ k * u * star k = v := by
  let a := star y * y
  let r : M := CFC.sqrt (matrixOf a)
  have hr_nonneg : 0 ≤ r := CFC.sqrt_nonneg _
  have hr_sq : r * r = matrixOf a :=
    CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg (matrixOf y))
  have ha_unit : IsUnit (matrixOf a) :=
    a.isUnit.map (Pi.evalRingHom (fun _ : Unit => M) ())
  have hr_unit : IsUnit r := isUnit_mul_self_iff.mp (hr_sq ▸ ha_unit)
  obtain ⟨p₀, hp₀⟩ := hr_unit
  let p : G := ⟨fun _ => p₀.val, fun _ => (p₀⁻¹ : Mˣ).val,
    funext fun _ => p₀.val_inv, funext fun _ => p₀.inv_val⟩
  have hp : matrixOf p = r := hp₀
  have hp_sq : p * p = a := matrixOf_injective (show matrixOf p * matrixOf p = matrixOf a by
    rw [hp, hr_sq])
  have hp_star : star p = p := matrixOf_injective (show star (matrixOf p) = matrixOf p by
    rw [hp]
    exact (Matrix.nonneg_iff_posSemidef.mp hr_nonneg).isHermitian.eq)
  have hp_inv_nonneg : 0 ≤ matrixOf p⁻¹ := by
    rw [show matrixOf p⁻¹ = (Ring.inverse (p₀ : M)) from (Ring.inverse_unit p₀).symm]
    exact (CFC.ringInverse_nonneg_iff_nonneg_of_isUnit p₀.isUnit).mpr (hp₀ ▸ hr_nonneg)
  have h' : (star y)⁻¹ * u * y⁻¹ = v := by
    calc
      _ = (star (y * u * star y))⁻¹ := by rw [star_mul, star_mul, star_star, hu]; group
      _ = v := by rw [h, hv, inv_inv]
  have ha : u * a * u⁻¹ = a⁻¹ := by
    calc
      _ = y⁻¹ * (y * u * star y) * y * u⁻¹ := by dsimp [a]; group
      _ = a⁻¹ := by rw [h, ← h']; dsimp [a]; group
  let q := u * p * u⁻¹
  have hq_sq : q * q = p⁻¹ * p⁻¹ := by
    calc
      _ = u * (p * p) * u⁻¹ := by dsimp [q]; group
      _ = p⁻¹ * p⁻¹ := by rw [hp_sq, ha, ← hp_sq, mul_inv_rev]
  have hq_nonneg : 0 ≤ matrixOf q := by
    change 0 ≤ matrixOf u * matrixOf p * matrixOf u⁻¹
    rw [← hu, hp]
    exact ((Matrix.nonneg_iff_posSemidef.mp hr_nonneg).mul_mul_conjTranspose_same _).nonneg
  have hq : q = p⁻¹ := matrixOf_injective
    ((CFC.mul_self_eq_mul_self_iff _ _ hq_nonneg hp_inv_nonneg).mp
      (congrArg matrixOf hq_sq))
  let k := y * p⁻¹
  have hk : star k = k⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc
      star k * k = p⁻¹ * (star y * y) * p⁻¹ := by dsimp [k]; rw [star_mul, star_inv, hp_star]; group
      _ = 1 := by change p⁻¹ * a * p⁻¹ = 1; rw [← hp_sq]; group
  refine ⟨k, hk, ?_⟩
  have hpu : p⁻¹ * u * p⁻¹ = u := by
    calc
      _ = q * u * p⁻¹ := by rw [hq]
      _ = u := by dsimp [q]; group
  calc
    k * u * star k = y * (p⁻¹ * u * p⁻¹) * star y := by
      dsimp [k]
      rw [star_mul, star_inv, hp_star]
      group
    _ = v := by rw [hpu, h]

/-- Twisted conjugacy under the complex general linear group restricts to twisted
conjugacy under the compact unitary group. -/
theorem twistedConjugacyInK (n : ℕ) : TwistedConjugacyInKStatement n := by
  intro σ J hJ hσ k k' hk hk' h
  obtain ⟨j, hj, hj_star, hj_sq⟩ := exists_hermitian_twist_unit σ J hJ hσ
  have hj_inv : star j = j⁻¹ := hj_star.trans (eq_inv_of_mul_eq_one_left hj_sq)
  obtain ⟨x, _, hx⟩ := h
  have unitary_mul_j (u : ComplexGroup n) (hu : u ∈ (compactInvolution n).unitary) :
      star (u * j) = (u * j)⁻¹ := by
    rw [star_mul, hj_inv, (mem_compactUnitary_iff_star u).mp hu, mul_inv_rev]
  have hh : x⁻¹ * (k * j) * star x⁻¹ = k' * j :=
    (twistedConj_mul_hermitian_twist_unit σ hσ hj hj_sq x k).symm.trans
      (congrArg (· * j) hx)
  obtain ⟨y, hy, he⟩ := exists_unitary_congruence (k * j) (k' * j) x⁻¹
      (unitary_mul_j k hk) (unitary_mul_j k' hk') hh
  refine ⟨y⁻¹, (mem_compactUnitary_iff_star _).mpr (by rw [star_inv, hy]), ?_⟩
  apply mul_right_cancel (b := j)
  rw [twistedConj_mul_hermitian_twist_unit σ hσ hj hj_sq, inv_inv]
  exact he

end Langlands.RealReductive
