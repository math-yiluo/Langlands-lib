import Langlands.Endoscopy.CoTempered.RationalValuations

/-! # Integral cocharacter coordinates for the six flag orders -/

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open BlockOrders

variable {b : ℕ+} {k N : ℕ}
set_option maxHeartbeats 1000000

/-- On the grouped positive residual exponents, the pair consisting of
wing and exponent distinguishes all signed block labels. -/
theorem Coordinate.eq_of_wing_weight {e : Fin k → ℝ} (pos : ∀ j, 0 < e j)
    (inj : Function.Injective e) {x y : Coordinate b k} (hw : x.wing = y.wing)
    (hx : (x.weight (exponents b e 0)).re = (y.weight (exponents b e 0)).re) : x = y := by
  cases x <;> cases y <;> norm_num [Coordinate.wing] at hw
  all_goals simp [Coordinate.weight, exponents] at hx ⊢
  all_goals first
    | apply Fin.ext; exact_mod_cast hx
    | exact inj hx
    | rename_i i j; linarith [pos i, pos j]
    | rename_i i; linarith [pos i]

/-- The signed sum using the coordinate coefficients is the negative
of the flag rank. Different labels are in different rank blocks. -/
structure FlagRanks (labels : Fin N → Coordinate b k) (s : Fin N → ℤ) where
  values : Index b k → ℤ
  weight : ∀ i, ∑ j, values j * Valuations.coefficient (labels i) j = -s i
  separates : ∀ i j, s i = s j → labels i = labels j

namespace FlagRanks
variable (labels : Fin N → Coordinate b k) (e : Fin k → ℝ)

local notation "x₀" => exponent labels e
local notation "a₀" => wings labels

noncomputable def linearValues (u v : ℤ) : Index b k → ℤ :=
  Sum.elim (fun i => -(u * rank x₀ ((Coordinate.pos i).weight (exponents b e 0)).re - v))
    (fun j => -(u * rank x₀ ((Coordinate.res j).weight (exponents b e 0)).re))

theorem values_pair (u v : ℤ) (i : Fin N) :
    ∑ j, linearValues labels e u v j * Valuations.coefficient (labels i) j =
      -(u * coarse x₀ i + v * a₀ i) := by
  let x := x₀
  change _ = -(u * rank x (((labels i).weight (exponents b e 0)).re) + v * (labels i).wing)
  have zero : rank x 0 = 0 := by
    have h := rank_neg x 0
    rw [neg_zero] at h
    omega
  generalize h : labels i = c
  unfold linearValues
  change ∑ j, Sum.elim (fun i => -(u * rank x ((Coordinate.pos i).weight (exponents b e 0)).re - v))
    (fun j => -(u * rank x ((Coordinate.res j).weight (exponents b e 0)).re)) j *
      Valuations.coefficient c j = _
  cases c <;> simp [Valuations.coefficient, Pi.single_apply, Coordinate.weight, Coordinate.wing,
    rank_neg, zero] <;> ring

variable (pos : ∀ j, 0 < e j) (inj : Function.Injective e)
  (a : Fin N → ℤ) (flip : a = wings labels ∨ a = -wings labels)

include pos inj flip in
private theorem same (i j : Fin N) (hx : (x₀) i = (x₀) j) (ha : a i = a j) : labels i = labels j := by
  apply Coordinate.eq_of_wing_weight pos inj _ hx
  change (a₀) i = (a₀) j
  rcases flip with rfl | rfl
  · exact ha
  · simpa only [Pi.neg_apply, neg_inj] using ha

private theorem bound (i : Fin N) : -1 ≤ (a₀) i ∧ (a₀) i ≤ 1 := (labels i).bounds

private noncomputable def build (u v : ℤ) (s : Fin N → ℤ)
    (eq : ∀ i, s i = u * coarse x₀ i + v * a i)
    (sep : ∀ i j, s i = s j → labels i = labels j)
    (flip : a = wings labels ∨ a = -wings labels) : FlagRanks labels s where
  values := linearValues labels e u (if a = wings labels then v else -v)
  weight i := by
    rw [values_pair, eq]
    split
    · rename_i h
      rw [h]
    · rename_i h
      rw [flip.resolve_left h, Pi.neg_apply, neg_mul, mul_neg]
  separates := sep

/-- The sorted flag, on either side of the rectangle. -/
noncomputable def sorted (pos : ∀ j, 0 < e j) (inj : Function.Injective e)
    (flip : a = wings labels ∨ a = -wings labels) :
    FlagRanks labels (BlockOrders.sorted x₀ a) := by
  refine build labels e a 3 1 _ (fun i => by simp only [BlockOrders.sorted, one_mul]) ?_ flip
  intro i j h
  have ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1 := by
    intro i
    have := bound labels i
    rcases flip with rfl | rfl
    · exact this
    · simp only [Pi.neg_apply]; omega
  have hij := (sorted_lt x₀ a ha i j).not.mp (not_lt.mpr h.ge)
  have hji := (sorted_lt x₀ a ha j i).not.mp (not_lt.mpr h.le)
  have hx : (x₀) i = (x₀) j := le_antisymm (not_lt.mp (fun t => hij (.inl t)))
    (not_lt.mp (fun t => hji (.inl t)))
  exact same labels e pos inj a flip i j hx (le_antisymm
    (not_lt.mp fun t => hji (.inr ⟨hx.symm, t⟩)) (not_lt.mp fun t => hij (.inr ⟨hx, t⟩)))

/-- The middle flag, on either side of the rectangle. -/
noncomputable def middle (pos : ∀ j, 0 < e j) (inj : Function.Injective e)
    (flip : a = wings labels ∨ a = -wings labels) :
    FlagRanks labels (BlockOrders.middle x₀ a) := by
  refine build labels e a 1 (2 * (N : ℤ) + 1) _ (fun i => by
    simp only [BlockOrders.middle, one_mul, add_comm]) ?_ flip
  intro i j h
  have hij := (middle_lt x₀ a i j).not.mp (not_lt.mpr h.ge)
  have hji := (middle_lt x₀ a j i).not.mp (not_lt.mpr h.le)
  have ha : a i = a j := le_antisymm (not_lt.mp (fun t => hji (.inl t)))
    (not_lt.mp (fun t => hij (.inl t)))
  exact same labels e pos inj a flip i j (le_antisymm
    (not_lt.mp fun t => hij (.inr ⟨ha, t⟩)) (not_lt.mp fun t => hji (.inr ⟨ha.symm, t⟩))) ha

/-- The bottom flag, on either side of the rectangle. -/
noncomputable def bottom (pos : ∀ j, 0 < e j) (inj : Function.Injective e)
    (flip : a = wings labels ∨ a = -wings labels) :
    FlagRanks labels (BlockOrders.bottom x₀ a) := by
  refine build labels e a (-1) (2 * (N : ℤ) + 1) _ (fun i => by
    simp only [BlockOrders.bottom, neg_one_mul, sub_eq_add_neg, add_comm]) ?_ flip
  intro i j h
  have hij := (bottom_lt x₀ a i j).not.mp (not_lt.mpr h.ge)
  have hji := (bottom_lt x₀ a j i).not.mp (not_lt.mpr h.le)
  have ha : a i = a j := le_antisymm (not_lt.mp (fun t => hji (.inl t)))
    (not_lt.mp (fun t => hij (.inl t)))
  exact same labels e pos inj a flip i j (le_antisymm
    (not_lt.mp fun t => hji (.inr ⟨ha.symm, t⟩)) (not_lt.mp fun t => hij (.inr ⟨ha, t⟩))) ha

end FlagRanks
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
