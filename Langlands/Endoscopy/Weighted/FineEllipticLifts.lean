import Langlands.Endoscopy.Weighted.LiftExpansion

/-! # Summing elliptic parameters modulo a smaller central subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
variable {T : Type*} [CommGroup T]

namespace LiftCoset

/-- The fibre of a projection of lift cosets has the order of the quotient
of their ambient subgroups. -/
theorem Projects.card_preimage {C A : LiftCoset T} (p : C.Projects A) (q : A.Lift) :
    Nat.card {x : C.Lift // p.project x = q} = C.fixedG.relIndex A.fixedG := by
  let B : LiftCoset T := ⟨C.s, C.fixedM, C.fixedM, le_rfl⟩
  let r : C.Projects B := ⟨rfl, rfl, C.fixed_le⟩
  have h : A.fixedG ≤ C.fixedM := p.levi.symm ▸ A.fixed_le
  have hb (x : B.Lift) : x = B.base := by
    apply Subtype.ext
    rw [← x.property.choose_spec, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).mpr x.property.choose.property, mul_one]
    rfl
  let e : {x : C.Lift // p.project x = q} ≃ Fibre p r q B.base :=
    { toFun := fun x => ⟨x.val, x.property, hb _⟩
      invFun := fun x => ⟨x.val, x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, fibre_card p r (sup_eq_right.mpr h), inf_eq_left.mpr h]

end LiftCoset

namespace EndoscopicLifts
variable (D : EndoscopicLifts T)

/-- A choice of finite-index subgroup by which to divide the set of lifts. -/
structure Refinement where
  U : Subgroup T
  le : U ≤ D.fixedG
  finiteIndex : U.relIndex D.fixedG ≠ 0

namespace Refinement
variable {D} (R : D.Refinement)

/-- The coset with the original Levi subgroup and refined ambient subgroup. -/
def coset : LiftCoset T := ⟨D.s, R.U, D.fixedM, R.le.trans D.fixed_le⟩

theorem projects : R.coset.Projects D.toLiftCoset := ⟨rfl, rfl, R.le⟩

/-- Refined parameters above a fixed elliptic lift. -/
def Fibre (q : D.inducedElliptic) := {x : R.coset.Lift // R.projects.project x = q.val}

theorem card_fibre (q : D.inducedElliptic) : Nat.card (R.Fibre q) = R.U.relIndex D.fixedG :=
  R.projects.card_preimage q.val

instance (q : D.inducedElliptic) : Fintype (R.Fibre q) := by
  have := Nat.finite_of_card_ne_zero ((R.card_fibre q).symm ▸ R.finiteIndex : Nat.card (R.Fibre q) ≠ 0)
  exact Fintype.ofFinite _

/-- All refined lifts whose image is elliptic. -/
abbrev Fine := Σ q : D.inducedElliptic, R.Fibre q

/-- Index of the refined subgroup in the induced centre. -/
def ambientIndex (q : D.inducedElliptic) : ℕ := R.U.relIndex (D.induced q.val)

theorem ambientIndex_eq (h : D.Full) (q : D.inducedElliptic) :
    R.ambientIndex q = R.U.relIndex D.fixedG * D.ambientIndex q := by
  have he : D.ambientIndex q = D.fixedG.relIndex (D.induced q.val) :=
    congrArg (fun H : Subgroup T => H.relIndex (D.induced q.val)) h.ambient
  rw [he, Subgroup.relIndex_mul_relIndex _ _ _ R.le (h.le q.val)]
  rfl

variable [Fintype D.inducedElliptic]

/-- Passing from the refined sum to the ordinary elliptic expansion.
The size of each fibre cancels the extra factor in the ambient index. -/
theorem expand_eq_sum (h : D.Full) (f : D.inducedElliptic → ℂ) :
    D.expand f = (D.leviIndex : ℂ) * ∑ t : R.Fine, (R.ambientIndex t.1 : ℂ)⁻¹ * f t.1 := by
  rw [expand, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, R.card_fibre, nsmul_eq_mul,
    R.ambientIndex_eq h, Nat.cast_mul, coefficient, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have hU : (R.U.relIndex D.fixedG : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr R.finiteIndex
  rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc (↑(R.U.relIndex D.fixedG) : ℂ),
    mul_left_comm (↑(R.U.relIndex D.fixedG) : ℂ), mul_inv_cancel₀ hU, mul_one, mul_assoc]

end Refinement
end EndoscopicLifts
end Langlands.Endoscopy.Weighted
