import Langlands.Endoscopy.Cover.QuadraticRootData
import Langlands.Endoscopy.Cover.QuadraticWeilMatrix
import Langlands.Endoscopy.Cover.EndoscopicSL2WeilProof
import Langlands.Endoscopy.TransferFactor.SL2DualSplitting

/-! # Quadratic Weil cochain with values in the dual torus -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative
open scoped Classical QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction

variable {F : Type} [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)] (u : Fˣ)

local notation "W" => Relative d u
local notation "q₀" => parity d u

/-- Projection to the Galois group of the eigenvalue field. -/
def fieldProjection : W →* (Extension d ≃ₐ[F] Extension d) :=
  (signIso d).toMonoidHom.comp (parity d u)

local notation "q" => fieldProjection d u
local notation "ρ" => fieldSign d

theorem fieldProjection_ker : (q).ker = (q₀).ker := by
  ext w
  change signIso d (parity d u w) = 1 ↔ parity d u w = 1
  exact (signIso d).map_eq_one_iff

theorem fieldProjection_index : (q).ker.index = 2 := by
  rw [fieldProjection_ker, parity_index]

theorem fieldProjection_act (w : W) : ρ (q w) = latticeSign (q₀ w) :=
  fieldSign_apply d _

theorem fieldProjection_inv_act (w : W) : ρ (q w)⁻¹ = latticeSign (q₀ w)⁻¹ := by
  rw [← map_inv, ← map_inv, fieldProjection_act]

theorem fieldProjection_dual (w : W) (t : SL2.Dual) :
    dualAct q ρ w t = dualAct q₀ latticeSign w t := by
  rw [dualAct, dualAct, fieldProjection_inv_act]

theorem fieldProjection_plus (n : ℤ) :
    plusStabilizer q ρ n = plusStabilizer q₀ latticeSign n := by
  ext w
  change ρ (q w) n = n ↔ latticeSign (q₀ w) n = n
  rw [fieldProjection_act]

theorem fieldProjection_pm (n : ℤ) :
    pmStabilizer q ρ n = pmStabilizer q₀ latticeSign n := by
  ext w
  change (ρ (q w) n = n ∨ ρ (q w) n = -n) ↔
    (latticeSign (q₀ w) n = n ∨ latticeSign (q₀ w) n = -n)
  rw [fieldProjection_act]

variable (χ : (Extension d)ˣ →* ℂˣ)

/-- The cochain for the positive base and the single orbit representative `2`. -/
def fieldCochain (w : W) : SL2.Dual :=
  chiCochain q ρ SL2.ambientPairing.toLinearMap SL2.roots (weilChi d u χ)
    (basePositive SL2.ambientPairing SL2.ambientBase) {2} (fun _ => {1})
    (fun _ => 1) (fun _ => flipLift d u) w

private theorem fieldGauge :
    basePositive SL2.ambientPairing SL2.ambientBase =
      choiceGauge q ρ {2} (fun _ => {1}) := by
  funext n
  apply propext
  simp [SL2.ambientBase_positive, choiceGauge]

private theorem gauge_self {Γ : Type} [Group Γ] (r : Representation ℤ Γ ℤ)
    (p : ℤ → Prop) (σ : Γ) :
    gaugeSign r (LinearMap.mul ℤ ℤ) SL2.roots p p σ = 1 := by
  apply Finset.prod_eq_one
  intro β hβ
  rw [Finset.mem_filter] at hβ
  tauto

theorem fieldCochain_one (w : W) : fieldCochain d u χ w (ofAdd 1) = χ w.left ^ 2 := by
  rw [← chiValue_eq, fieldCochain, fieldGauge d u, chiValue]
  change chiCochain q ρ (LinearMap.mul ℤ ℤ) SL2.roots _ _ _ _ _ _ w (ofAdd 1) =
    chiCochain q₀ latticeSign (LinearMap.mul ℤ ℤ) SL2.roots _ _ _ _ _ _ w (ofAdd 1)
  simp only [chiCochain, gauge_self, orbitCochain, chiSection, fieldProjection_pm,
    fieldProjection_plus, fieldProjection_inv_act]

variable {d u χ}

theorem fieldWeil_data (hu : u ∉ normSubgroup d) (hχ : IsChi d χ) :
    IsWeilChiDatum q ρ SL2.roots (weilChi d u χ) := by
  have h := (weil F d u hu χ χ hχ).2.1
  constructor
  · simp only [fieldProjection_plus]
    exact h.map_mul
  · simp only [fieldProjection_plus]
    exact h.neg
  · simp only [fieldProjection_plus, fieldProjection_act]
    exact h.galois
  · simp only [fieldProjection_act]
    exact h.symmetric

theorem fieldWeil_choices (hu : u ∉ normSubgroup d) (hχ : IsChi d χ) :
    IsChiChoice q ρ SL2.roots {2} (fun _ => {1}) (fun _ => 1) (fun _ => flipLift d u) := by
  have h := (weil F d u hu χ χ hχ).2.2.1
  refine ⟨h.subset, ?_, ?_, ?_, ?_⟩
  · simp only [fieldProjection_act]
    exact h.orbit
  · simp only [fieldProjection_pm]
    exact h.transversal
  · simp only [fieldProjection_plus]
    exact h.v₀_mem
  · simp only [fieldProjection_plus, fieldProjection_pm]
    exact h.pm_transversal

theorem fieldCochain_inv (u : Fˣ) (hχ : IsChi d χ) (w : Relative d u) :
    (fieldCochain d u χ w)⁻¹ = relativeParameter d u (inverseRestriction χ) w := by
  apply SL2.j_injective
  apply congrArg Data.SL2EllipticTorus.torus
  change (fieldCochain d u χ w (ofAdd 1))⁻¹ =
    relativeParameter d u (inverseRestriction χ) w (ofAdd 1)
  rw [fieldCochain_one, relativeParameter_apply]
  exact congrArg Inv.inv (hχ.parameter w.left)

end Langlands.Endoscopy.Cover.EndoscopicSL2
