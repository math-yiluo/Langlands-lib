import Langlands.Endoscopy.Cover.QuadraticWeilPairing

/-! # Character parameters for the quadratic relative Weil group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative
open scoped Classical QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction

variable {F : Type} [Field F] (d : F) (u : Fˣ)
local notation "W" => Relative d u
local notation "q" => parity d u
local notation "i₀" => unitLift d u
local notation "j₀" => flipLift d u

/-- The parameter of a character, normalized to be trivial on the chosen flip. -/
def relativeParameter (θ : Torus d →* ℂˣ) (w : W) : SL2.Dual :=
  zpowersHom ℂˣ (θ (hilbertMap d w.left))

theorem relativeParameter_apply (θ : Torus d →* ℂˣ) (w : W) :
    relativeParameter d u θ w (ofAdd 1) = θ (hilbertMap d w.left) := by
  change θ (hilbertMap d w.left) ^ (1 : ℤ) = _
  rw [zpow_one]

private theorem dual_ext_one {a b : SL2.Dual} (h : a (ofAdd 1) = b (ofAdd 1)) : a = b := by
  apply MonoidHom.ext
  intro x
  have he : (ofAdd (1 : ℤ)) ^ x.toAdd = x := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  simpa only [← map_zpow, he] using congrArg (fun t => t ^ x.toAdd) h

theorem dualAct_parity (w : W) (t : SL2.Dual) :
    dualAct q latticeSign w t = if w.right = 1 then t else t⁻¹ := by
  rcases Int.units_eq_one_or w.right with h | h
  · rw [ite_eq_left h]
    apply MonoidHom.ext
    intro a
    change t (ofAdd (((w.right)⁻¹ : ℤˣ).val * a.toAdd)) = _
    simp [h]
  · rw [h, ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1)]
    apply MonoidHom.ext
    intro a
    change t (ofAdd (((w.right)⁻¹ : ℤˣ).val * a.toAdd)) = (t a)⁻¹
    simp [h]

private theorem hilbert_star (x : (Extension d)ˣ) :
    hilbertMap d (star x) = (hilbertMap d x)⁻¹ := by
  apply Subtype.ext
  change star x / star (star x) = (x / star x)⁻¹
  rw [star_star, inv_div]

theorem relativeParameter_cocycle (θ : Torus d →* ℂˣ) :
    IsDualCocycle q latticeSign (relativeParameter d u θ) := by
  intro w v
  have he : (w * v).left = w.left * (if w.right = 1 then v.left else star v.left) *
      (if w.right = 1 ∨ v.right = 1 then 1 else scalarUnits d u) := rfl
  apply dual_ext_one
  rw [dualAct_parity, MonoidHom.mul_apply, relativeParameter_apply, relativeParameter_apply, he]
  by_cases hw : w.right = 1
  · simp [hw, relativeParameter_apply]
  · by_cases hv : v.right = 1 <;>
      simp [hw, hv, hilbert_star, hilbertMap_scalarUnits, relativeParameter_apply]

theorem relativeParameter_chi [Fact (¬ IsSquare d)] {χ : (Extension d)ˣ →* ℂˣ}
    (hχ : IsChi d χ) (w : W) : relativeParameter d u (inverseRestriction χ) w =
      zpowersHom ℂˣ (chiValue d u χ w)⁻¹ := by
  rw [relativeParameter, chiValue_eq]
  change zpowersHom ℂˣ (χ (hilbertMap d w.left).val)⁻¹ = zpowersHom ℂˣ (rootParameter χ w.left)⁻¹
  rw [hχ.parameter]

variable [Fact (¬ IsSquare d)] [CharZero F]

theorem relativePair_parameter (θ : Torus d →* ℂˣ) :
    relativePair d u (relativeParameter d u θ) = θ := by
  have h : ∃ η : Torus d →* ℂˣ, ∀ x, η (hilbertMap d x) =
      relativeParameter d u θ (i₀ x) (ofAdd 1) :=
    ⟨θ, fun x => (relativeParameter_apply d u θ (i₀ x)).symm⟩
  rw [relativePair, dite_eq_left h]
  apply MonoidHom.ext
  intro z
  obtain ⟨x, rfl⟩ := hilbertMap_surjective z
  exact (h.choose_spec x).trans (relativeParameter_apply d u θ (i₀ x))

private theorem flip_coboundary (a : SL2.Dual) : ∃ t : SL2.Dual, a = t⁻¹ * t⁻¹ := by
  let z := (a (ofAdd 1))⁻¹
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) zero_lt_two
  have hn : x ≠ 0 := fun h => z.ne_zero (by rw [← hx, h, zero_pow (by decide : 2 ≠ 0)])
  let b := Units.mk0 x hn
  have hb : b ^ 2 = z := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)
  refine ⟨zpowersHom ℂˣ b, dual_ext_one ?_⟩
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply]
  change a (ofAdd 1) = (b ^ (1 : ℤ))⁻¹ * (b ^ (1 : ℤ))⁻¹
  rw [zpow_one, ← mul_inv, ← sq, hb, inv_inv]

variable {d u} (hl : LocalClasses d) (hu : u ∉ normSubgroup d) {c : Relative d u → SL2.Dual}

include hl hu in
/-- Every cocycle differs from the normalized parameter of its character by a coboundary. -/
theorem relativeParameter_pair (hc : IsDualCocycle q latticeSign c) :
    ∃ t : SL2.Dual, ∀ w, c w = relativeParameter d u (relativePair d u c) w *
      (dualAct q latticeSign w t * t⁻¹) := by
  obtain ⟨t, ht⟩ := flip_coboundary (c j₀)
  refine ⟨t, fun w => ?_⟩
  have hi : c (i₀ w.left) = relativeParameter d u (relativePair d u c) w := by
    apply dual_ext_one
    rw [relativeParameter_apply, relativePair_apply hl hu hc]
  rw [dualAct_parity, ← hi]
  rcases Int.units_eq_one_or w.right with hw | hw
  · have he : i₀ w.left = w := NormalizedTwoCocycle.Extension.ext rfl hw.symm
    rw [ite_eq_left hw, he]
    apply dual_ext_one
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel, mul_one]
  · have he : i₀ w.left * j₀ = w := by
      apply NormalizedTwoCocycle.Extension.ext
      · change w.left * (if (1 : ℤˣ) = 1 then 1 else star 1) *
          (if (1 : ℤˣ) = 1 ∨ (-1 : ℤˣ) = 1 then 1 else scalarUnits d u) = w.left
        simp
      · change (1 : ℤˣ) * (-1) = w.right
        rw [one_mul, hw]
    rw [hw, ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1), ← ht, ← dualAct_unitLift d u (c j₀) w.left,
      ← hc, he]

include hl hu in
theorem relativePair_eq_iff (hc : IsDualCocycle q latticeSign c) (θ : Torus d →* ℂˣ) :
    relativePair d u c = θ ↔ ∃ t : SL2.Dual, ∀ w, c w = relativeParameter d u θ w *
      (dualAct q latticeSign w t * t⁻¹) := by
  constructor
  · rintro rfl
    exact relativeParameter_pair hl hu hc
  · rintro ⟨t, ht⟩
    apply MonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := hilbertMap_surjective z
    rw [relativePair_apply hl hu hc, ht, dualAct_unitLift, MonoidHom.mul_apply,
      MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel, mul_one, relativeParameter_apply]
    rfl

include hl hu in
theorem relativePair_chi_iff (hc : IsDualCocycle q latticeSign c)
    {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ) :
    relativePair d u c = inverseRestriction χ ↔ ∃ t : SL2.Dual, ∀ w,
      c w = zpowersHom ℂˣ (chiValue d u χ w)⁻¹ * (dualAct q latticeSign w t * t⁻¹) := by
  simp only [relativePair_eq_iff hl hu hc, relativeParameter_chi d u hχ]

end Langlands.Endoscopy.Cover.EndoscopicSL2
