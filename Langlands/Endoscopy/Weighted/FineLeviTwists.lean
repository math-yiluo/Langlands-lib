import Langlands.Endoscopy.Weighted.FineTraceComparison

/-! # Partition of refined elliptic lifts by twists of the Levi datum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.EndoscopicLifts.TraceCenters
open scoped Classical
variable {T : Type*} [CommGroup T] {D : EndoscopicLifts T} (Z : D.TraceCenters)

/-- The classes of central twists in the original Levi. -/
abbrev Twist := D.M ⧸ Z.U.subgroupOf D.M

/-- Retain the twist of the Levi represented by a refined lift. -/
def twist (R : D.Refinement) (s : R.Fine) : Z.Twist :=
  let z := s.2.val.property.choose
  QuotientGroup.mk (⟨z.val, D.fixedM_le z.property⟩ : D.M)

theorem twist_mk (R : D.Refinement) (hU : R.U ≤ Z.U) (s : R.Fine) (z : D.M)
    (hz : QuotientGroup.mk (D.s * z.val) = s.2.val.val) :
    Z.twist R s = QuotientGroup.mk z := by
  let x := s.2.val.property.choose
  have hx : QuotientGroup.mk (D.s * x.val) = s.2.val.val := s.2.val.property.choose_spec
  apply QuotientGroup.eq.mpr
  change x.val⁻¹ * z.val ∈ Z.U
  apply hU
  have h := QuotientGroup.eq.mp (hx.trans hz.symm)
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h

/-- The fibre over a given twist is the intersection of the refined elliptic
parameters with the corresponding translate of the smaller Levi subgroup. -/
theorem twist_eq_iff (R : D.Refinement) (hU : R.U ≤ Z.U) (s : R.Fine) (z : D.M) :
    Z.twist R s = QuotientGroup.mk z ↔
      ∃ u : Z.U, QuotientGroup.mk (D.s * (z.val * u.val)) = s.2.val.val := by
  constructor
  · intro h
    let x := s.2.val.property.choose
    have hx := QuotientGroup.eq.mp h.symm
    change z.val⁻¹ * x.val ∈ Z.U at hx
    refine ⟨⟨_, hx⟩, ?_⟩
    dsimp only
    rw [mul_inv_cancel_left]
    exact s.2.val.property.choose_spec
  · rintro ⟨u, hu⟩
    rw [Z.twist_mk R hU s ⟨z.val * u.val, D.M.mul_mem z.property (Z.original u.property)⟩ hu]
    symm
    apply QuotientGroup.eq.mpr
    change z.val⁻¹ * (z.val * u.val) ∈ Z.U
    rw [inv_mul_cancel_left]
    exact u.property

variable [Fintype D.inducedElliptic]

/-- A common count on the coarse summands is the average of the fine traces
when the trace on each coarse summand splits over the corresponding fibre. -/
theorem average (R : D.Refinement) (hM : D.M ≤ D.M')
    (a : ℂ) (coarse : Z.Twist → ℂ) (f : R.Fine → ℂ)
    (hcount : ∀ z, coarse z = a)
    (hsplit : ∀ z, coarse z = ∑ s : {s : R.Fine // Z.twist R s = z}, f s.val) :
    a = (Z.U.relIndex D.M : ℂ)⁻¹ * ∑ s : R.Fine, f s := by
  have hm := Z.original_ne_zero hM
  have : Finite Z.Twist := Nat.finite_of_card_ne_zero hm
  let _ := Fintype.ofFinite Z.Twist
  have hcard : Fintype.card Z.Twist = Z.U.relIndex D.M := by
    rw [← Nat.card_eq_fintype_card]; rfl
  have hmc : (Z.U.relIndex D.M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [← Fintype.sum_fiberwise (Z.twist R) f]
  simp_rw [← hsplit, hcount]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, inv_mul_cancel_left₀ hmc]

end Langlands.Endoscopy.Weighted.EndoscopicLifts.TraceCenters
