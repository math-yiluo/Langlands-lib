import Langlands.Endoscopy.Real.ProductRealCode

/-! # Regular starting weights with prescribed central residues -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open NumberField Parameter CM

universe u v w
variable {s : Shape} {D : RealData.{w} s}

namespace CentreChart

variable (C : CentreChart D) (B : ℕ) (r : s.I → ℕ)

/-- Spacing in half-weight units. -/
def step : ℕ := C.period * (B + 1)

theorem step_ge : B + C.period ≤ C.step B := by
  rw [step, mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left B C.positive) _

/-- Orthogonal plane half-weights carry the specified residues. The odd
weights use the same spacing, and lines stay at zero. -/
def start (i : s.I) : ℕ :=
  let q := C.step B * (i.val + 1)
  match s.kind i with
  | .line _ => 0
  | .orthogonal => 2 * (q + r i % C.period)
  | .symplectic => 2 * q + 1

theorem start_weights (i : s.I) : (s.kind i).Weight (C.start B r i) := by
  have hp := C.positive
  have hq := Nat.le_mul_of_pos_right (C.step B) (show 0 < i.val + 1 from Nat.succ_pos _)
  have hd := C.step_ge B
  unfold start
  cases s.kind i with
  | line => rfl
  | orthogonal => exact ⟨by dsimp; omega, even_two_mul _⟩
  | symplectic => exact ⟨_,rfl⟩

private theorem start_bounds (i : s.I) (hi : s.rank i = 2) :
    2 * (C.step B * (i.val + 1)) ≤ C.start B r i ∧
    C.start B r i < 2 * (C.step B * (i.val + 1)) + 2 * C.period := by
  have hp := C.positive
  have hr := Nat.mod_lt (r i) hp
  unfold start
  unfold Shape.rank at hi
  cases he : s.kind i with
  | line => rw [he] at hi; exact ((by decide : (1 : ℕ+) ≠ 2) hi).elim
  | orthogonal | symplectic => dsimp; omega

theorem start_separated : Separated s B (C.start B r) := by
  have hp := C.positive
  have hd := C.step_ge B
  have gap (i j : s.I) (h : i < j) (hi : s.rank i = 2) (hj : s.rank j = 2) :
      2 * B + C.start B r i < C.start B r j := by
    have hi' := (C.start_bounds B r i hi).2
    have hj' := (C.start_bounds B r j hj).1
    have ht := Nat.mul_le_mul_left (C.step B) (Nat.succ_le_succ (show i.val + 1 ≤ j.val from h))
    rw [Nat.mul_succ (C.step B) (i.val + 1)] at ht
    change C.step B * (i.val + 1) + C.step B ≤ C.step B * (j.val + 1) at ht
    omega
  constructor
  · intro i hi
    have hq := Nat.le_mul_of_pos_right (C.step B) (show 0 < i.val + 1 from Nat.succ_pos _)
    have hl := (C.start_bounds B r i hi).1
    omega
  · intro i j h hi hj
    exact (lt_or_gt_of_ne h).imp (fun h' => gap i j h' hi hj) (fun h' => gap j i h' hj hi)

theorem weight_start : C.weight (C.start B r) = ∏ i : Orthogonal s, C.coord i ^ r i.val := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : C.start B r i.val / 2 = r i.val % C.period +
      C.period * ((B + 1) * (i.val.val + 1)) := by
    unfold start
    rw [i.property]
    dsimp only [step]
    rw [← mul_assoc C.period, Nat.mul_div_cancel_left _ (show 0 < 2 by decide), add_comm]
  have hpow (a : ℕ) : C.coord i ^ (C.period * a) = 1 := by
    erw [pow_mul, C.torsion, one_pow]
  have hr := congrArg (fun n : ℕ => C.coord i ^ n) (Nat.mod_add_div (r i.val) C.period)
  erw [pow_add, hpow, mul_one] at hr
  erw [he, pow_add, hpow, mul_one, hr]

variable {x : RealSum} {k : s.I → ℕ}

/-- The input only needs a discrete parameter at the distinguished place.
The starting discrete parameter is constructed from the new weights. -/
def problem (hx : Discrete D x k) (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (χ : D.Z →* ℂˣ) : Problem D where
  phi := x
  initial := k
  atDistinguished := hx
  mu := C.start 0 r
  base := ⟨_, hx.reweight hs hc (C.start_weights 0 r) (C.start_separated 0 r)⟩
  regular := C.start_separated 0 r
  bound := B
  auxiliaryCharacter := χ

theorem common_start (hx : Discrete D x k) (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (hC : C.Reads) (χ : D.Z →* ℂˣ) (hr : (∏ i : Orthogonal s, C.coord i ^ r i.val) / C.shift = χ)
    {K : Type u} [Field K] [NumberField K] {L : Type v} [Field L] [NumberField L]
    (T : CentralTests s K) (U : CentralTests s L) (u₀ : InfinitePlace K) (t : InfinitePlace L) :
    let P := C.problem B r hx hs hc χ
    CommonScales P u₀ (T.corrected P u₀ 1) t (U.corrected P t 1) := by
  apply C.corrected _ T U u₀ t hC hs hc
  change C.weight (C.start 0 r) / C.shift = χ
  rwa [C.weight_start]

end CentreChart
end Langlands.Endoscopy.Real.ProductGlobalization
