import Langlands.Endoscopy.Weighted.CyclicOrbitList
import Langlands.Endoscopy.Weighted.RestrictedOrbitIndex
import Mathlib.Algebra.BigOperators.Fin

/-! # Frobenius coinvariants and ordinary indices around a cycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupTheory CyclicTwists
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace CyclicTwists
variable {J : Type u} [CommGroup J] (n : ℕ) (σ : J ≃* J)

/-- Product of the local coordinate classes for the return map. -/
def cycleProduct : (Fin (n+1) → J) →* GroupTheory.TwistCoinvariants σ where
  toFun a := ∏ i, GroupTheory.twistClass σ (a i)
  map_one' := by simp
  map_mul' _ _ := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

theorem cycleProduct_first (a : J) : cycleProduct n σ (first n a) = GroupTheory.twistClass σ a := by
  change ∏ i, GroupTheory.twistClass σ (first n a i) = _
  rw [Fin.prod_univ_succ]
  simp

theorem cycleProduct_shift (a : Fin (n+1) → J) :
    cycleProduct n σ (groupShift n σ a) = cycleProduct n σ a := by
  have h (x : J) : GroupTheory.twistClass σ (σ x) = GroupTheory.twistClass σ x := by
    symm
    apply (MonoidHom.div_mem_ker_iff (GroupTheory.twistClass σ)).mp
    rw [MonoidHom.mem_ker, GroupTheory.twistClass, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨x, (div_eq_mul_inv _ _).symm⟩
  change ∏ i, GroupTheory.twistClass σ (rotate n σ.toMonoidHom a i) = ∏ i, GroupTheory.twistClass σ (a i)
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun i => GroupTheory.twistClass σ (a i))]
  simp only [rotate_zero, rotate_succ, MulEquiv.coe_toMonoidHom, h, mul_comm]

theorem cycleProduct_boundary (a : Fin (n+1) → J) :
    cycleProduct n σ (twistChange (groupShift n σ) a) = 1 := by
  change cycleProduct n σ (a * (groupShift n σ a)⁻¹) = 1
  rw [map_mul, map_inv, cycleProduct_shift, mul_inv_cancel]

/-- Removing successive boundaries leaves just the return equation. -/
theorem first_factor (a : Fin (n+1) → J) :
    a = twistChange (groupShift n σ) (partialProduct a) *
      first n (a 0 * σ (partialProduct a (Fin.last n))) := by
  funext i
  change a i = (partialProduct a i * (rotate n σ.toMonoidHom (partialProduct a) i)⁻¹) * _
  cases i using Fin.cases with
  | zero =>
    rw [partialProduct_zero, rotate_zero, first_zero, one_mul, MulEquiv.coe_toMonoidHom,
      mul_comm (a 0), inv_mul_cancel_left]
  | succ j => rw [first_succ, mul_one, partialProduct_succ, rotate_succ, mul_inv_cancel_right]

theorem cycleProduct_ker : (cycleProduct n σ).ker = (twistChange (groupShift n σ)).range := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hv := congrArg (cycleProduct n σ) (first_factor n σ a)
    rw [h, map_mul, cycleProduct_boundary, one_mul, cycleProduct_first, eq_comm,
      GroupTheory.twistClass, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hv
    obtain ⟨b, hb⟩ := hv
    have he : a 0 * σ (partialProduct a (Fin.last n)) * σ b = b := by
      rw [← hb]
      exact inv_mul_cancel_right b (σ b)
    have hs := solve_rotate σ.toMonoidHom a b he
    exact ⟨_, (eq_mul_inv_iff_mul_eq.mpr hs).symm⟩
  · rintro ⟨b, rfl⟩
    exact cycleProduct_boundary n σ b

theorem cycleProduct_surjective : Function.Surjective (cycleProduct n σ) := by
  intro c
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (twistChange σ).range c
  exact ⟨first n a, cycleProduct_first n σ a⟩

/-- The cyclic coinvariants are those of the return map. -/
def cycleComparison : GroupTheory.TwistCoinvariants (groupShift n σ) ≃*
    GroupTheory.TwistCoinvariants σ :=
  (QuotientGroup.quotientMulEquivOfEq (cycleProduct_ker n σ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (cycleProduct_surjective n σ))

theorem cycleComparison_apply (a : Fin (n+1) → J) :
    cycleComparison n σ (GroupTheory.twistClass (groupShift n σ) a) =
      ∏ i, GroupTheory.twistClass σ (a i) := rfl

end CyclicTwists

namespace LangSubgroup.IndexedOrbits
variable {G J : Type u} [Group G] [CommGroup J] {S : LangSubgroup G} {I : Type t}
    {Y : Type w} [AddCommGroup Y] (O : S.IndexedOrbits J I Y) (n : ℕ)

/-- Pass from a return-map list to the entire cycle, retaining its ordinary indices. -/
def cycle : (S.cycle n).IndexedOrbits (Fin (n+1) → J) I Y where
  orbits := O.orbits.cycle n O.action.toMonoidHom O.compat
  action := groupShift n O.action
  compat := entries_rotate n (F := O.action.toMonoidHom) O.compat
  value := O.value
  compare := (cycleComparison n O.action).trans O.compare
  sign i := (congrArg O.compare (cycleProduct_first n O.action (O.orbits.twist i))).trans (O.sign i)

theorem cycle_compare (z : Fin (n+1) → J) :
    (O.cycle n).compare (GroupTheory.twistClass (O.cycle n).action z) =
      ∏ i, O.compare (GroupTheory.twistClass O.action (z i)) :=
  map_prod O.compare (fun i => GroupTheory.twistClass O.action (z i)) Finset.univ

theorem cycle_lang (lang : ∀ a ∈ S.integral.comap O.orbits.embed,
    ∃ b ∈ S.integral.comap O.orbits.embed, a * O.action b = b)
    (z : Fin (n+1) → J) (hz : z ∈ (S.cycle n).integral.comap (O.cycle n).orbits.embed) :
    ∃ b ∈ (S.cycle n).integral.comap (O.cycle n).orbits.embed, z * (O.cycle n).action b = b := by
  refine lang_rotate n O.action.toMonoidHom (S.integral.comap O.orbits.embed) ?_ lang z hz
  intro a ha
  change O.orbits.embed (O.action a) ∈ S.integral
  rw [← O.compat]
  exact S.stable _ ha

end LangSubgroup.IndexedOrbits
end Langlands.Endoscopy.Weighted
