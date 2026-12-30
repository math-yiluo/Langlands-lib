import Langlands.Endoscopy.Weighted.RestrictedCosets
import Langlands.Endoscopy.Weighted.CyclicTwists

/-! # The integral Lang equation along a Frobenius cycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CyclicTwists
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

namespace CyclicTwists
variable {G : Type u} [Group G] (n : ℕ)

/-- The cyclic shift with an endomorphism on the return edge. -/
def rotate (f : G →* G) : (Fin (n+1) → G) →* (Fin (n+1) → G) where
  toFun x := Fin.cases (f (x (Fin.last n))) (fun i => x i.castSucc)
  map_one' := by funext i; cases i using Fin.cases <;> simp
  map_mul' x y := by funext i; cases i using Fin.cases <;> simp

variable {n}
@[simp] theorem rotate_zero (f : G →* G) (x : Fin (n+1) → G) :
    rotate n f x 0 = f (x (Fin.last n)) := rfl

@[simp] theorem rotate_succ (f : G →* G) (x : Fin (n+1) → G) (i : Fin n) :
    rotate n f x i.succ = x i.castSucc := by simp [rotate]

/-- Successively solve all equations except the return equation, starting at one. -/
def partialProduct (a : Fin (n+1) → G) : Fin (n+1) → G :=
  Fin.induction (motive := fun _ => G) 1 (fun i g => a i.succ * g)

@[simp] theorem partialProduct_zero (a : Fin (n+1) → G) : partialProduct a 0 = 1 :=
  Fin.induction_zero _ _

@[simp] theorem partialProduct_succ (a : Fin (n+1) → G) (i : Fin n) :
    partialProduct a i.succ = a i.succ * partialProduct a i.castSucc := Fin.induction_succ _ _ i

theorem partialProduct_mem {H : Subgroup G} {a : Fin (n+1) → G} (h : ∀ i, a i ∈ H)
    (i : Fin (n+1)) : partialProduct a i ∈ H := by
  induction i using Fin.induction with
  | zero => rw [partialProduct_zero]; exact H.one_mem
  | succ j ih => rw [partialProduct_succ]; exact H.mul_mem (h _) ih

theorem solve_rotate (f : G →* G) (a : Fin (n+1) → G) (b : G)
    (h : a 0 * f (partialProduct a (Fin.last n)) * f b = b) :
    a * rotate n f (fun i => partialProduct a i * b) = (fun i => partialProduct a i * b) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Pi.mul_apply, rotate_zero, map_mul, ← mul_assoc, h, partialProduct_zero, one_mul]
  | succ j => rw [Pi.mul_apply, rotate_succ, partialProduct_succ, mul_assoc]

/-- Integral Lang on a single return map gives integral Lang on all factors. -/
theorem lang_rotate (n : ℕ) (f : G →* G) (H : Subgroup G) (hs : ∀ x ∈ H, f x ∈ H)
    (hl : ∀ x ∈ H, ∃ b ∈ H, x * f b = b) (a : Fin (n+1) → G) (ha : ∀ i, a i ∈ H) :
    ∃ b : Fin (n+1) → G, (∀ i, b i ∈ H) ∧ a * rotate n f b = b := by
  obtain ⟨b, hb, h⟩ := hl _ (H.mul_mem (ha 0) (hs _ (partialProduct_mem ha (Fin.last n))))
  exact ⟨_, fun i => H.mul_mem (partialProduct_mem ha i) hb, solve_rotate f a b h⟩

theorem rotate_fixed (f : G →* G) (x : Fin (n+1) → G) :
    rotate n f x = x ↔ f (x 0) = x 0 ∧ ∀ i, x i = x 0 := by
  constructor
  · intro h
    have hc (i : Fin (n+1)) : x i = x 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => rw [← congrFun h j.succ, rotate_succ, ih]
    exact ⟨by simpa only [rotate_zero, hc (Fin.last n)] using congrFun h 0, hc⟩
  · rintro ⟨h, hc⟩
    funext i
    cases i using Fin.cases with
    | zero => rw [rotate_zero, hc, h]
    | succ j => rw [rotate_succ, hc j.castSucc, hc j.succ]

end CyclicTwists

namespace LangSubgroup
variable {G : Type u} [Group G] (S : LangSubgroup G) (n : ℕ)

/-- The geometric factors of a place of degree `n+1`, with `S.frob` the return map. -/
def cycle : LangSubgroup (Fin (n+1) → G) where
  integral := {
    carrier := {a | ∀ i, a i ∈ S.integral}
    one_mem' := fun _ => S.integral.one_mem
    mul_mem' := fun hx hy i => S.integral.mul_mem (hx i) (hy i)
    inv_mem' := fun hx i => S.integral.inv_mem (hx i) }
  frob := rotate n S.frob
  stable a ha := by
    intro i
    cases i using Fin.cases with
    | zero => exact S.stable _ (ha _)
    | succ j => rw [rotate_succ]; exact ha _
  lang := lang_rotate n S.frob S.integral S.stable S.lang

theorem cycle_bijective (h : Function.Bijective S.frob) : Function.Bijective (S.cycle n).frob :=
  (groupShift n (MulEquiv.ofBijective S.frob h)).bijective

theorem cycle_reflects (h : ∀ g, S.frob g ∈ S.integral → g ∈ S.integral)
    (g : Fin (n+1) → G) (hg : (S.cycle n).frob g ∈ (S.cycle n).integral) :
    g ∈ (S.cycle n).integral := by
  change ∀ i, rotate n S.frob g i ∈ S.integral at hg
  intro i
  cases i using Fin.lastCases with
  | last => exact h _ (hg 0)
  | cast j => simpa only [rotate_succ] using hg j.succ

theorem cycle_fixed (g : Fin (n+1) → G) :
    g ∈ (S.cycle n).fixed ↔ g 0 ∈ S.fixed ∧ ∀ i, g i = g 0 := by
  change (∀ i, g i ∈ S.integral) ∧ rotate n S.frob g = g ↔ _
  rw [rotate_fixed]
  exact ⟨fun h => ⟨⟨h.1 0, h.2.1⟩, h.2.2⟩,
    fun h => ⟨fun i => (h.2 i).symm ▸ h.1.1, h.1.2, h.2⟩⟩

theorem diagonal_fixed (g : G) : diagonal n g ∈ (S.cycle n).fixed ↔ g ∈ S.fixed := by
  rw [cycle_fixed]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ => rfl⟩⟩

/-- The constant tuple of a coset modulo the fixed integral subgroup. -/
def diagonalCoset : G ⧸ S.fixed → (Fin (n+1) → G) ⧸ (S.cycle n).fixed :=
  Quotient.map' (diagonal n) fun g h hgh => by
    rw [QuotientGroup.leftRel_apply] at hgh
    rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul, diagonal_fixed]
    exact hgh

theorem diagonalCoset_mk (g : G) : S.diagonalCoset n (QuotientGroup.mk g) =
    QuotientGroup.mk (diagonal n g) := rfl

theorem diagonalCoset_smul (g : G) (x : G ⧸ S.fixed) :
    S.diagonalCoset n (g • x) = diagonal n g • S.diagonalCoset n x := by
  induction x using QuotientGroup.induction_on with
  | _ b => rfl

/-- Read one coordinate at the fixed integral level. -/
def cycleCoordinate (i : Fin (n+1)) :
    ((Fin (n+1) → G) ⧸ (S.cycle n).fixed) → G ⧸ S.fixed :=
  Quotient.map' (fun x => x i) fun g h hgh => by
    rw [QuotientGroup.leftRel_apply] at hgh ⊢
    have hfix := (S.cycle_fixed n (g⁻¹ * h)).mp hgh
    change (g⁻¹ * h) i ∈ S.fixed
    rw [hfix.2]
    exact hfix.1

theorem cycleCoordinate_smul (i : Fin (n+1)) (g : Fin (n+1) → G)
    (x : (Fin (n+1) → G) ⧸ (S.cycle n).fixed) :
    S.cycleCoordinate n i (g • x) = g i • S.cycleCoordinate n i x := by
  induction x using QuotientGroup.induction_on with
  | _ b => rfl

@[simp] theorem cycleCoordinate_diagonal (i : Fin (n+1)) (x : G ⧸ S.fixed) :
    S.cycleCoordinate n i (S.diagonalCoset n x) = x := by
  induction x using QuotientGroup.induction_on with
  | _ b => rfl

theorem stabilizes_diagonal (g : Fin (n+1) → G) (x : G ⧸ S.fixed) :
    g • S.diagonalCoset n x = S.diagonalCoset n x ↔ g 0 • x = x ∧ ∀ i, g i = g 0 := by
  constructor
  · intro h
    have h0 := congrArg (S.cycleCoordinate n 0) h
    rw [cycleCoordinate_smul, cycleCoordinate_diagonal] at h0
    refine ⟨h0, ?_⟩
    induction x using QuotientGroup.induction_on with
    | _ b =>
      change QuotientGroup.mk (g * diagonal n b) = (QuotientGroup.mk (diagonal n b) :
        (Fin (n+1) → G) ⧸ (S.cycle n).fixed) at h
      have H := ((S.cycle_fixed n _).mp (QuotientGroup.eq.mp h.symm)).2
      intro i
      have hi : b⁻¹ * (g i * b) = b⁻¹ * (g 0 * b) := H i
      exact mul_right_cancel (mul_left_cancel hi)
  · rintro ⟨h, hc⟩
    have e : g = diagonal n (g 0) := funext hc
    exact (congrArg (fun a => a • S.diagonalCoset n x) e).trans
      ((S.diagonalCoset_smul n _ x).symm.trans (congrArg (S.diagonalCoset n) h))

end LangSubgroup
end Langlands.Endoscopy.Weighted
