import Langlands.Covering.KazhdanPatterson.KPRealSimpleBorelCovariance
import Langlands.Covering.KazhdanPatterson.KPRealQuarterTurnInverse

/-! # Affine transport of continued real quarter turns -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.GeneralLinear Langlands.Whittaker
open Langlands.GeneralLinear.PositiveSpherical
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining

namespace Langlands.KazhdanPatterson

universe v w

variable {m : ℕ} {i j : Fin (m + 1)}

variable {W : Type v} [Group W] {E : Type w} [Group E]
  {q : W →* GeneralLinear (m + 1) ℝ} {n : ℕ}
  (hn : (n : ℝ) ≠ 0) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W)
  (hk : ∀ z ∈ q.ker, z ^ n = 1) (hij : i.val + 1 = j.val)
  (ι : W →* E)

open Langlands.LocalFactor.Archimedean

local notation "V" => (Fin (m + 1) → ℂ)
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "liftU" => (glUpperUnipotentSplitting n hn q hq hc hk).default.val
local notation "perm" => permutation (m + 1) ℝ (Equiv.swap i j)
local notation "J" => (fun a : Fin (m + 1) → ℝˣ => ((|(a i : ℝ)⁻¹ * (a j : ℝ)|⁻¹ : ℝ) : ℂ))
local notation "K" => (fun (w : W) (f : V → E → ℂ) (ν : V) (g : E) (t : ℝ) =>
  f ν (ι (w * liftU (kpRealSimpleRoot hij t)) * g))

/-- The pointwise change of real root coordinate underlying `kpRealSimpleBorelCovariance`. -/
theorem kpRealSimpleBorelKernel (d a : Fin (m + 1) → ℝˣ) (w b : W)
    (hw : q w = perm * Iwasawa.diagonalUnits d) (hb : q b = Iwasawa.diagonalUnits a)
    (f : E → ℂ) (hU : ∀ u g, f (ι (liftU u) * g) = f g)
    (B : ℂ) (hB : ∀ g, f (ι (w * b * w⁻¹) * g) = B * f g)
    (u : upperUnipotent (m + 1) ℝ) (g : E) (t : ℝ) :
    f (ι (w * liftU (kpRealSimpleRoot hij t)) * (ι (b * liftU u) * g)) =
      B * f (ι (w * liftU (kpRealSimpleRoot hij (u.val i j + (a i : ℝ)⁻¹ * (a j : ℝ) * t))) * g) := by
  let l := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let α := (a i : ℝ)⁻¹ * (a j : ℝ)
  let x := kpRealSimpleRoot hij
  let s := Equiv.swap i j
  change f (ι (w * l (x t)) * (ι (b * l u) * g)) = B * f (ι (w * l (x (u.val i j + α * t))) * g)
  have hscale (t : ℝ) : b⁻¹ * l (x t) * b = l (x (α * t)) := by
    have hmat : q b⁻¹ * (x t).val * (q b⁻¹)⁻¹ = (x (α * t)).val := by
      rw [map_inv, inv_inv, hb]
      change (Iwasawa.diagonalUnits a)⁻¹ *
          PositiveSpherical.transvectionUnit i j (ne_of_succ hij) t * Iwasawa.diagonalUnits a =
        PositiveSpherical.transvectionUnit i j (ne_of_succ hij) (α * t)
      rw [mul_assoc, transvectionUnit_mul_diagonalUnits, inv_mul_cancel_left]
    have hmem : q b⁻¹ * (x t).val * (q b⁻¹)⁻¹ ∈ upperUnipotent (m + 1) ℝ := by
      rw [hmat]
      exact (x (α * t)).property
    have h := conj_glUpperUnipotentSplitting hn hq hc hk b⁻¹ (x t) hmem
    change b⁻¹ * l (x t) * b⁻¹⁻¹ = l ⟨_, hmem⟩ at h
    rw [inv_inv, show (⟨_, hmem⟩ : upperUnipotent (m + 1) ℝ) = x (α * t) from
      Subtype.ext hmat] at h
    exact h
  let c := u.val i j + α * t
  let z := x (α * t) * u * (x c)⁻¹
  have hz : z.val i j = 0 := transvection_conj_entry hij u.property (α * t)
  have hperm :
      permutation (m + 1) ℝ s * z.val * (permutation (m + 1) ℝ s)⁻¹ ∈
        upperUnipotent (m + 1) ℝ := by
    have hs : (permutation (m + 1) ℝ s)⁻¹ = permutation (m + 1) ℝ s := by simp [s]
    simpa only [simpleReflection, hs, s] using
      (permutation_inv_conj_mem_upperUnipotent_of_entry hij z.property hz)
  have hconj : q w * z.val * (q w)⁻¹ ∈ upperUnipotent (m + 1) ℝ := by
    rw [hw]
    exact monomial_conj_mem_upperUnipotent s d hperm
  have hl := conj_glUpperUnipotentSplitting hn hq hc hk w z hconj
  change w * l z * w⁻¹ = l ⟨_, hconj⟩ at hl
  have hmove : l (x t) * b = b * l (x (α * t)) := by
    rw [← hscale t]
    group
  have hsplit : w * l (x t) * (b * l u) =
      w * b * w⁻¹ * (w * l z * w⁻¹) * (w * l (x c)) := by
    rw [mul_assoc w, ← mul_assoc (l (x t)), hmove]
    simp only [z, map_mul, map_inv]
    group
  rw [← mul_assoc, ← map_mul, hsplit, map_mul, map_mul, mul_assoc, mul_assoc,
    hB, hl, hU]

theorem kpRealQuarterTurnCovariance (d : RealCharacterData) (e : Fin (m + 1) → ℝˣ)
    (w : W) (hw : q w = perm * Iwasawa.diagonalUnits e) (F M : V → E → ℂ)
    (hU : ∀ ν u g, F ν (ι (liftU u) * g) = F ν g)
    (hM : IsKPSelectedLocalContinuation volume gap d.exponent.re d.lFactor.denominator M id (K w F))
    (a : Fin (m + 1) → ℝˣ) (b : W) (hb : q b = Iwasawa.diagonalUnits a)
    (B : V → ℂ) (hB : Differentiable ℂ B)
    (he : ∀ ν g, F ν (ι (w * b * w⁻¹) * g) = B ν * F ν g)
    (ν : V) (hν : -1 < d.exponent.re + (gap ν).re)
    (u : upperUnipotent (m + 1) ℝ) (g : E) :
    M ν (ι (b * liftU u) * g) = B ν * J a * M ν g := by
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  refine kpRealRootValue_eqOn (n := n) (ne_of_succ hij) d (hM.1 _)
    ((hB.differentiableOn.mul_const (J a)).mul (hM.1 g)) ?_ hν
  intro η hη
  let z := gap η
  let Q := d.lFactor.denominator
  have h₁ := (hM.2 η hη (ι (b * liftU u) * g)).2.2
  have h₂ := (hM.2 η hη g).2.2
  have hmove := kpRealSimpleBorelCovariance hn hq hc hk hij ι e a w b hw hb (F η) (hU η)
    (B η) (he η) u g
  change Q (z + 1) * M η (ι (b * liftU u) * g) = Q (z + 1) * (B η * J a * M η g)
  exact h₁.trans ((congrArg (Q z * ·) hmove).trans (by
    rw [mul_left_comm _ (B η * J a), mul_left_comm (Q (z + 1)) (B η * J a)]
    exact congrArg (B η * J a * ·) h₂.symm))

theorem kpRealQuarterTurnUnipotent (d : RealCharacterData) (e : Fin (m + 1) → ℝˣ)
    (w : W) (hw : q w = perm * Iwasawa.diagonalUnits e) (F M : V → E → ℂ)
    (hU : ∀ ν u g, F ν (ι (liftU u) * g) = F ν g)
    (hM : IsKPSelectedLocalContinuation volume gap d.exponent.re d.lFactor.denominator M id (K w F))
    (ν : V) (hν : -1 < d.exponent.re + (gap ν).re)
    (u : upperUnipotent (m + 1) ℝ) (g : E) :
    M ν (ι (liftU u) * g) = M ν g := by
  simpa using kpRealQuarterTurnCovariance hn hq hc hk hij ι d e w hw F M hU hM 1 1 (by simp)
    (fun _ => 1) (differentiable_const _) (by simp) ν hν u g

private theorem conjugateDiagonal (e a : Fin (m + 1) → ℝˣ) (w b : W)
    (hw : q w = perm * Iwasawa.diagonalUnits e) (hb : q b = Iwasawa.diagonalUnits a) :
    q (w⁻¹ * b * w) = Iwasawa.diagonalUnits (a ∘ Equiv.swap i j) := by
  rw [map_mul, map_mul, map_inv, hw, hb, mul_inv_rev, mul_assoc _ _ (Iwasawa.diagonalUnits a),
    mul_assoc, ← mul_assoc _ _ (Iwasawa.diagonalUnits e), permutation_inv_mul_diagonalUnits_mul,
    ← map_mul, ← map_inv, ← map_mul, mul_comm (a ∘ Equiv.swap i j), inv_mul_cancel_left]

/-- The forward Borel law determines the affine substitution for the reverse
kernel. The multiplier `R` represents the change of flat parameter. -/
def KPRealQuarterTurnTransportStatement : Prop :=
  ∀ (d : RealCharacterData) (e e' : Fin (m + 1) → ℝˣ) (w : W),
    q w = perm * Iwasawa.diagonalUnits e → q w⁻¹ = perm * Iwasawa.diagonalUnits e' →
  ∀ (F M : V → E → ℂ), (∀ ν u g, F ν (ι (liftU u) * g) = F ν g) →
    IsKPSelectedLocalContinuation volume gap d.exponent.re d.lFactor.denominator M id (K w F) →
  ∀ (ν ν' : V), -1 < d.exponent.re + (gap ν).re →
  ∀ (R : V → E → ℂ), (∀ η u g, R η (ι (liftU u) * g) = R η g) →
  ∀ (a : Fin (m + 1) → ℝˣ) (b : W), q b = Iwasawa.diagonalUnits a →
    (∃ B : V → ℂ, Differentiable ℂ B ∧ ∀ η g, F η (ι b * g) = B η * F η g) →
    (∀ (b' : W), q b' = Iwasawa.diagonalUnits (a ∘ Equiv.swap i j) →
      ∃ D : V → ℂ, Differentiable ℂ D ∧ D ν' = 1 ∧ ∀ η g, R η (ι b' * g) = D η * R η g) →
    let G := fun η g => R η g * M ν g
    ∀ (u : upperUnipotent (m + 1) ℝ) (g : E),
    let y := ι (b * liftU u) * g
    ∃ (s α : ℝ) (P : V → ℂ), α ≠ 0 ∧ Differentiable ℂ P ∧
      (∀ η t, K w⁻¹ G η y t = P η * K w⁻¹ G η g (s + α * t)) ∧
      P ν' * ((|α|⁻¹ : ℝ) : ℂ) * F ν g = F ν y

private theorem jacobian_swap (a : Fin (m + 1) → ℝˣ) :
    J (a ∘ Equiv.swap i j) * J a = 1 := by
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ← Complex.ofReal_mul, ← mul_inv, ← abs_mul]
  rw [show (a j : ℝ)⁻¹ * (a i : ℝ) * ((a i : ℝ)⁻¹ * (a j : ℝ)) = 1 by
      rw [mul_assoc, mul_inv_cancel_left₀ (a i).ne_zero, inv_mul_cancel₀ (a j).ne_zero],
    abs_one, inv_one, Complex.ofReal_one]

set_option maxHeartbeats 600000 in
theorem kpRealQuarterTurnTransport : KPRealQuarterTurnTransportStatement hn hq hc hk hij ι := by
  intro d e e' w hw hw' F M hU hM ν ν' hν R hR a b hb hB hD G u g y
  obtain ⟨B, hdB, hB⟩ := hB
  let a' := a ∘ Equiv.swap i j
  let b' := w⁻¹ * b * w
  have hb' : q b' = Iwasawa.diagonalUnits a' := conjugateDiagonal e a w b hw hb
  obtain ⟨D, hdD, hD₁, hD⟩ := hD b' hb'
  have he (η : V) (z : E) : F η (ι (w * b' * w⁻¹) * z) = B η * F η z := by
    rw [show w * b' * w⁻¹ = b by dsimp only [b']; group, hB]
  have hm (z : E) : M ν (ι b' * z) = B ν * J a' * M ν z := by
    simpa only [map_one, mul_one] using kpRealQuarterTurnCovariance hn hq hc hk hij ι d e w hw
      F M hU hM a' b' hb' B hdB he ν hν 1 z
  let P := fun η => D η * (B ν * J a')
  have hu (η : V) (v : upperUnipotent (m + 1) ℝ) (z : E) : G η (ι (liftU v) * z) = G η z := by
    dsimp only [G]
    rw [hR, kpRealQuarterTurnUnipotent hn hq hc hk hij ι d e w hw F M hU hM ν hν]
  have hp (η : V) (z : E) : G η (ι (w⁻¹ * b * w⁻¹⁻¹) * z) = P η * G η z := by
    rw [inv_inv]
    change R η (ι b' * z) * M ν (ι b' * z) = D η * (B ν * J a') * (R η z * M ν z)
    rw [hD, hm]
    ring
  refine ⟨u.val i j, (a i : ℝ)⁻¹ * (a j : ℝ), P,
    mul_ne_zero (inv_ne_zero (a i).ne_zero) (a j).ne_zero, hdD.mul_const _, ?_, ?_⟩
  · intro η t
    exact kpRealSimpleBorelKernel hn hq hc hk hij ι e' a w⁻¹ b hw' hb (G η) (hu η) (P η)
      (hp η) u g t
  · change D ν' * (B ν * J a') * J a * F ν g = F ν (ι (b * liftU u) * g)
    rw [hD₁, one_mul, mul_assoc (B ν), jacobian_swap, mul_one, map_mul, mul_assoc (ι b), hB, hU]

end Langlands.KazhdanPatterson
