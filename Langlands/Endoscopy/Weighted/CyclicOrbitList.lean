import Langlands.Endoscopy.Weighted.CyclicLang
import Langlands.Endoscopy.Weighted.RestrictedOrbits

/-! # Local orbit representatives along a Frobenius cycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CyclicTwists MulAction
universe u t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace CyclicTwists
variable (n : ℕ) {G J : Type u} [Group G] [Group J]

/-- Put the return twist at position zero. -/
def first : J →* (Fin (n+1) → J) where
  toFun a := Fin.cases a (fun _ => 1)
  map_one' := by funext i; cases i using Fin.cases <;> simp
  map_mul' _ _ := by funext i; cases i using Fin.cases <;> simp

@[simp] theorem first_zero (a : J) : first n a 0 = a := rfl
@[simp] theorem first_succ (a : J) (i : Fin n) : first n a i.succ = 1 := by simp [first]

/-- Componentwise centralizer embedding. -/
def entries (e : J →* G) : (Fin (n+1) → J) →* (Fin (n+1) → G) where
  toFun a i := e (a i)
  map_one' := funext fun _ => map_one e
  map_mul' _ _ := funext fun _ => map_mul e _ _

@[simp] theorem entries_apply (e : J →* G) (a : Fin (n+1) → J) (i : Fin (n+1)) :
    entries n e a i = e (a i) := rfl

theorem entries_rotate {e : J →* G} {f : G →* G} {F : J →* J}
    (h : ∀ a, f (e a) = e (F a)) (a : Fin (n+1) → J) :
    rotate n f (entries n e a) = entries n e (rotate n F a) := by
  funext i
  cases i using Fin.cases <;> simp only [rotate_zero, rotate_succ, entries_apply, h]

theorem unfold_equation {e : J →* G} {f : G →* G} {F : J →* J}
    (h : ∀ a, f (e a) = e (F a)) (a : Fin (n+1) → J) (g : Fin (n+1) → G)
    (ha : entries n e a = g / rotate n f g) :
    g = entries n e (partialProduct a) * diagonal n (g 0) ∧
      e (a 0 * F (partialProduct a (Fin.last n))) = g 0 / f (g 0) := by
  have he := eq_div_iff_mul_eq'.mp ha
  have hp (i : Fin (n+1)) : e (partialProduct a i) * g 0 = g i := by
    induction i using Fin.induction with
    | zero => rw [partialProduct_zero, map_one, one_mul]
    | succ j ih =>
      rw [partialProduct_succ, map_mul, mul_assoc, ih]
      simpa only [Pi.mul_apply, entries_apply, rotate_succ] using congrFun he j.succ
  refine ⟨funext fun i => (hp i).symm, eq_div_iff_mul_eq'.mpr ?_⟩
  rw [map_mul, ← h, mul_assoc, ← map_mul, hp]
  exact congrFun he 0

end CyclicTwists

namespace LangSubgroup.LocalOrbits
variable {G J : Type u} [Group G] [CommGroup J] {S : LangSubgroup G} {I : Type t}
    (O : S.LocalOrbits J I) (n : ℕ) (F : J →* J) (hf : ∀ a, S.frob (O.embed a) = O.embed (F a))

theorem cycle_equation (i : I) :
    entries n O.embed (first n (O.twist i)) = (S.cycle n).defect (S.diagonalCoset n (O.rep i)) := by
  have h (x : G ⧸ S.fixed) : (S.cycle n).defect (S.diagonalCoset n x) = first n (S.defect x) := by
    induction x using QuotientGroup.induction_on with
    | _ g =>
      rw [diagonalCoset_mk, defect_mk, defect_mk]
      funext j
      change g / rotate n S.frob (diagonal n g) j = _
      cases j using Fin.cases with
      | zero => rfl
      | succ k => rw [first_succ, rotate_succ]; exact (div_eq_mul_inv g g).trans (mul_inv_cancel g)
  rw [h, ← O.equation]
  funext j
  cases j using Fin.cases <;> simp only [entries_apply, first_zero, first_succ, map_one]

include hf in
theorem cycle_covers (x : (Fin (n+1) → G) ⧸ (S.cycle n).fixed)
    (hx : ∀ j, O.test (S.cycleCoordinate n j x)) (a : Fin (n+1) → J)
    (ha : entries n O.embed a = (S.cycle n).defect x) :
    ∃ i t, entries n O.embed t • S.diagonalCoset n (O.rep i) = x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    rw [defect_mk] at ha
    obtain ⟨hg, hz⟩ := unfold_equation n hf a g ha
    have hx0 : O.test (QuotientGroup.mk (g 0)) := hx 0
    obtain ⟨i, b, hb⟩ := O.covers _ hx0 _ (hz.trans (S.defect_mk (g 0)).symm)
    refine ⟨i, partialProduct a * diagonal n b, ?_⟩
    rw [map_mul, mul_smul, show entries n O.embed (diagonal n b) = diagonal n (O.embed b) from rfl,
      ← diagonalCoset_smul, hb, diagonalCoset_mk]
    exact congrArg QuotientGroup.mk hg.symm

/-- The full cycle has the original index set, diagonal representatives, and twists
concentrated on the return edge. -/
def cycle : (S.cycle n).LocalOrbits (Fin (n+1) → J) I where
  embed := entries n O.embed
  inj _ _ h := funext fun i => O.inj (congrFun h i)
  test x := ∀ j, O.test (S.cycleCoordinate n j x)
  stable a x := forall_congr' fun j => by rw [cycleCoordinate_smul, entries_apply, O.stable]
  rep i := S.diagonalCoset n (O.rep i)
  good i j := by rw [cycleCoordinate_diagonal]; exact O.good i
  twist i := first n (O.twist i)
  equation := O.cycle_equation n
  covers := O.cycle_covers n F hf
  separate i k a b h := by
    have h0 := congrArg (S.cycleCoordinate n 0) h
    simp only [cycleCoordinate_smul, entries_apply, cycleCoordinate_diagonal] at h0
    exact O.separate i k _ _ h0

theorem cycle_level (i : I) :
    (stabilizer _ ((O.cycle n F hf).rep i)).comap (O.cycle n F hf).embed =
      ((stabilizer G (O.rep i)).comap O.embed).map (diagonal n) := by
  ext a
  change entries n O.embed a • S.diagonalCoset n (O.rep i) = S.diagonalCoset n (O.rep i) ↔ _
  rw [stabilizes_diagonal]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨a 0, h, funext fun j => O.inj (he j).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨hb, fun _ => rfl⟩

end LangSubgroup.LocalOrbits
end Langlands.Endoscopy.Weighted
