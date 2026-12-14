import Langlands.Representation.Unramified.TwoBlockHeckeEvaluation
import Langlands.BaseChange.DeterminantSupportReduction

/-! # Spherical eigenfunctions under determinant twist and two-block induction -/

noncomputable section

namespace Langlands.Unramified

open MeasureTheory Langlands.Correspondence Langlands.GeneralLinear Langlands.RankinSelberg
open Langlands.RankinSelberg.TwoBlockJacquet Langlands.GodementJacquet.TwoBlock
open Langlands.BaseChange Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {r : ℕ}
local notation:max "Gₚ" n:max => GeneralLinear (n + 1) F.Carrier

/-- A right spherical function with the prescribed Hecke evaluation at every point. -/
def IsSphericalHeckeEigenfunction (r : ℕ) (s : Eigenvalues (r + 1)) (b : Gₚ r → ℂ) : Prop :=
  (∀ g (k : sphericalOpenSubgroup F r), b (g * k.val) = b g) ∧
  ∀ x, HasSphericalHeckeEvaluation F r s (fun g => b (x * g))

variable {F} {s : Eigenvalues (r + 1)} {b : GeneralLinear (r + 1) F.Carrier → ℂ}

private theorem continuous_of_spherical (hk : ∀ g (k : sphericalOpenSubgroup F r),
    b (g * k.val) = b g) : Continuous b := by
  have hb : IsLocallyConstant b := by
    refine (IsLocallyConstant.iff_exists_open b).2 fun g => ?_
    let K := sphericalOpenSubgroup F r
    refine ⟨(fun x => g⁻¹ * x) ⁻¹' (K : Set (Gₚ r)),
      K.isOpen.preimage (continuous_const.mul continuous_id), by simp, ?_⟩
    intro x hx
    simpa only [mul_inv_cancel_left] using hk g ⟨g⁻¹ * x, hx⟩
  exact hb.continuous

theorem HasSphericalHeckeEvaluation.const_mul (hb : HasSphericalHeckeEvaluation F r s b) (c : ℂ) :
    HasSphericalHeckeEvaluation F r s (fun g => c * b g) := by
  obtain ⟨hc, ω, hω, he⟩ := hb
  refine ⟨continuous_const.mul hc, ω, hω, fun f => ?_⟩
  simp_rw [fun g => mul_left_comm (f g) c (b g), integral_const_mul, he]
  ring

theorem IsSphericalHeckeEigenfunction.standard (hb : IsSphericalHeckeEigenfunction F r s b)
    (x : Gₚ r) (j : Fin (r + 2)) :
    (∫ g, standardHeckeElement F r j g * b (x * g) ∂sphericalHaar F r) =
      standardHeckeScalar F s j * b x := by
  obtain ⟨ω, hω, he⟩ := (hb.2 x).2
  simpa only [hω j, mul_one] using he (standardHeckeElement F r j)

/-- Multiplication by an unramified determinant character scales the spectrum. -/
theorem IsSphericalHeckeEigenfunction.determinant (hb : IsSphericalHeckeEigenfunction F r s b)
    (z : ℂˣ) : IsSphericalHeckeEigenfunction F r (Eigenvalues.scale z s)
      (fun g => (F.canonicalTopologicalData.determinantUnramifiedCharacter (r + 1) z g : ℂ) * b g) := by
  let T := F.canonicalTopologicalData
  let χ := T.determinantUnramifiedCharacter (r + 1) z
  have hk (g : Gₚ r) (k : sphericalOpenSubgroup F r) :
      (χ (g * k.val) : ℂ) * b (g * k.val) = (χ g : ℂ) * b g := by
    have hdet := (T.normalizedAbs_eq_one_iff_valuation_eq_one
      (GeneralLinear.determinant (k : Gₚ r))).2 (valuation_det_of_mem_spherical k.property)
    have he : χ k.val = 1 := by
      rw [show χ = T.determinantUnramifiedCharacter (r + 1) z from rfl,
        T.determinantUnramifiedCharacter_apply, (T.ord_eq_zero_iff_normalizedAbs _).2 hdet, zpow_zero]
    rw [map_mul, he, mul_one, hb.1]
  refine ⟨hk, fun x => ?_⟩
  obtain ⟨ω, hω, he⟩ := (hb.2 x).2
  refine ⟨(continuous_of_spherical (b := fun g => (χ g : ℂ) * b g) hk).comp
    ((continuous_const (y := x)).mul continuous_id), _, IsSatakeCharacter.comp_determinantTwist F r hω z, fun f => ?_⟩
  calc
    _ = ∫ g, (χ x : ℂ) * (determinantTwist F r z f g * b (x * g)) ∂sphericalHaar F r := by
      congr 1
      funext g
      change f g * ((χ (x * g) : ℂ) * b (x * g)) = (χ x : ℂ) * ((χ g : ℂ) * f g * b (x * g))
      rw [map_mul, Units.val_mul]
      ring
    _ = _ := by
      rw [integral_const_mul, he, AlgHom.comp_apply]
      simp only [mul_one]
      exact mul_left_comm _ _ _

variable (F) {t : ℕ} {m : Fin 2 → ℕ} (h : ∑ i, (m i + 1) = t + 1)
local notation "B" => succBlockShape m h
local notation "Rect" => Matrix (Fin (m 0 + 1)) (Fin (m 1 + 1)) F.Carrier

/-- The ambient eigenfunction identity follows from the two separate block
identities on the normalized restriction to the upper block parabolic. -/
theorem isSphericalHeckeEigenfunction_twoBlock (z : Fin (t + 1) → ℂˣ)
    (b : Gₚ t → ℂ) (hk : ∀ g (k : sphericalOpenSubgroup F t), b (g * k.val) = b g)
    (C : Gₚ (m 0) → Gₚ (m 1) → ℂ)
    (hp : ∀ (L : (B).Levi F.Carrier) (x : Rect), b (parabolicPoint h (L, x)) =
      (F.canonicalTopologicalData.leviHalfModulus B L : ℂ) * C (L 0) (L 1))
    (h₀ : ∀ d, IsSphericalHeckeEigenfunction F (m 0) (Eigenvalues.ofTuple (fun i => z ((B).index 0 i)))
      (fun a => C a d))
    (h₁ : ∀ a, IsSphericalHeckeEigenfunction F (m 1) (Eigenvalues.ofTuple (fun i => z ((B).index 1 i)))
      (C a)) : IsSphericalHeckeEigenfunction F t (Eigenvalues.ofTuple z) b := by
  refine ⟨hk, fun x => ?_⟩
  have hc := continuous_of_spherical (b := b) hk
  obtain ⟨q, k, hk', rfl⟩ := SphericalProduct.exists_parabolic_mul_spherical F B x
  obtain ⟨L₀, x₀, he⟩ : ∃ (L : (B).Levi F.Carrier) (y : Rect), parabolicPoint h (L, y) = q.val⁻¹ := by
    let p := parabolicCoord h q⁻¹
    exact ⟨p.1, p.2, parabolicPoint_parabolicCoord h q⁻¹⟩
  let δ := (F.canonicalTopologicalData.leviHalfModulus B L₀⁻¹ : ℂ)
  have hq : HasSphericalHeckeEvaluation F t (Eigenvalues.ofTuple z) (fun g => b (q.val * g)) := by
    refine hasSphericalHeckeEvaluation_twoBlock F h z _ (hc.comp ((continuous_const (y := q.val)).mul continuous_id))
      (fun g u => by rw [← mul_assoc, hk])
      (fun a d => δ * C ((L₀⁻¹) 0 * a) ((L₀⁻¹) 1 * d)) ?_ ?_ ?_
    · intro L y
      rw [show q.val = (parabolicPoint h (L₀, x₀))⁻¹ by rw [he, inv_inv],
        parabolicPoint_inv_mul, hp, map_mul, Units.val_mul]
      dsimp only [δ, Pi.mul_apply]
      ring
    · rw [mul_one]
      exact ((h₀ _).2 _).const_mul δ
    · intro a
      exact ((h₁ _).2 _).const_mul δ
  obtain ⟨ω, hω, hev⟩ := hq.2
  refine ⟨hc.comp (continuous_const.mul continuous_id), ω, hω, fun f => ?_⟩
  calc
    _ = ∫ g, f (k * g) * b (q.val * (k * g)) ∂sphericalHaar F t := by
      congr 1
      funext g
      exact congrArg₂ (· * ·) (Hecke.HeckeAlgebra.Corner.leftInvariant _ _ _ f ⟨k, hk'⟩ g).symm
        (congrArg b (mul_assoc q.val k g))
    _ = _ := by
      rw [integral_mul_left_eq_self (fun g => f g * b (q.val * g)) k, hev]
      dsimp only
      rw [mul_one, mul_one]
      exact congrArg (ω f * ·) (hk q.val ⟨k, hk'⟩).symm


end Langlands.Unramified
