import Langlands.Stabilization.Descent.DescentCompact
import Mathlib.Tactic.Group

/-! # Transport of levels and the character at a place outside V -/

namespace Langlands.Stabilization.Descent

universe u

namespace DescentCompact

variable (P : DescentCompact)

private theorem moved : (P.j (P.γ (P.g * P.h)))⁻¹ • P.η ∈ P.O := by
  have h := (P.preserves _).mpr P.integral
  have hi : P.i⁻¹ • P.η = P.η := by
    exact inv_smul_eq_iff.mpr P.fixed.symm
  rw [P.factor, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, hi] at h
  rw [P.transport, map_mul, mul_inv_rev, inv_inv, mul_inv_rev, mul_inv_rev,
    mul_smul, mul_smul, mul_smul]
  exact h

private theorem normalizes (x : P.G) :
    P.k⁻¹ * x * P.k ∈ P.K.map P.j ↔ x ∈ P.K.map P.j := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨P.γ t, (P.normal t).mpr ht, ?_⟩
    rw [P.transport, h]
    group
  · rintro ⟨t, ht, rfl⟩
    refine ⟨P.γ.symm t, (P.normal _).mp (by simpa), ?_⟩
    have h := P.transport (P.γ.symm t)
    rw [P.γ.apply_symm_apply] at h
    rw [h]
    group

private theorem mem_level (a : P.G) (x : P.S) :
    x ∈ P.level a ↔ a⁻¹ * P.π x * a ∈ P.K.map P.j := by
  change MulAut.conj a⁻¹ (P.π x) ∈ P.K.map P.j ↔ _
  rw [MulAut.conj_apply, inv_inv]

private theorem levels (m r : P.R) (hr : r ∈ P.K)
    (heq : P.k * P.j P.g * P.j P.h = P.j m * P.j P.star * P.j r * P.k)
    (e : P.S ≃* P.S) (he : ∀ x, P.π (e x) = P.i * P.j m * P.π x * (P.i * P.j m)⁻¹) :
    (P.level (P.j P.star)).map e.toMonoidHom = P.level (P.y * P.j P.h) := by
  have hm : P.j r ∈ P.K.map P.j := ⟨r, hr, rfl⟩
  have hy : P.y * P.j P.h = P.i * (P.j m * P.j P.star * P.j r * P.k) := by
    rw [← heq, P.factor]
    group
  apply Subgroup.ext
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [Subgroup.mem_map_equiv, e.symm_apply_apply, P.mem_level, P.mem_level, he, hy]
  have eqn : ∀ a b c d t : P.G,
      (a * (b * c * d * P.k))⁻¹ * (a * b * t * (a * b)⁻¹) * (a * (b * c * d * P.k)) =
        P.k⁻¹ * (d⁻¹ * (c⁻¹ * t * c) * d) * P.k := by
    intros
    group
  rw [eqn, P.normalizes, (P.K.map P.j).mul_mem_cancel_right hm,
    (P.K.map P.j).mul_mem_cancel_left ((P.K.map P.j).inv_mem hm)]

end DescentCompact

theorem descentCompact : DescentCompactStatement.{u} := by
  intro P
  obtain ⟨m, hm, r, hr, heq⟩ := P.decompose _ P.base P.moved
  have heq' := congrArg P.j heq
  rw [P.transport, map_mul, map_mul, map_mul] at heq'
  have h : P.k * P.j P.g * P.j P.h = P.j m * P.j P.star * P.j r * P.k := by
    rw [← heq']
    group
  obtain ⟨e, he⟩ := P.lift m hm
  have hw := congrArg P.ω heq
  rw [P.invariant, map_mul, map_mul, map_mul, P.unramified r hr, mul_one] at hw
  have hw' : P.ω m = P.ω (P.g * P.h * P.star⁻¹) := by
    rw [map_mul, map_mul, map_inv, hw, mul_inv_cancel_right]
  refine ⟨m, ⟨hm, e, he, P.levels m r hr h e he⟩, ⟨r, hr, h⟩, hw', ?_⟩
  rw [map_mul, P.agree m hm, hw', map_mul, map_mul, map_inv, mul_inv_rev,
    mul_inv_rev, mul_inv_rev, inv_inv]
  ac_rfl

end Langlands.Stabilization.Descent
