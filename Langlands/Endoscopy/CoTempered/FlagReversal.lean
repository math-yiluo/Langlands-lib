import Langlands.Endoscopy.CoTempered.FlagRanks

/-! # Signed reversal on the three flag orders -/

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open BlockOrders

variable {b : ℕ+} {k N : ℕ}
set_option maxHeartbeats 1200000

namespace Coordinate

/-- Exchange the two moving wings and reverse the string within each. -/
def reversed : Coordinate b k → Coordinate b k
  | .pos i => .neg i.rev
  | .neg i => .pos i.rev
  | .res j => .res j
  | .dual j => .dual j
  | .zero => .zero

@[simp] theorem reversed_reversed (c : Coordinate b k) : c.reversed.reversed = c := by
  cases c <;> simp [reversed]

theorem reversed_weight (e : Fin k → ℝ) (s : ℂ) (c : Coordinate b k) :
    c.reversed.weight (exponents b e s) = c.weight (exponents b e (-s)) := by
  cases c <;> simp [reversed, weight, exponents] <;> ring

theorem reversed_wing (c : Coordinate b k) : c.reversed.wing = -c.wing := by
  cases c <;> simp [reversed, wing]

end Coordinate

namespace Reversal

variable {V : Type*} [AddCommGroup V]

/-- Action on the moving and fixed axes of an additive group. -/
def axes (y : Index b k → V) : Index b k → V :=
  Sum.elim (fun i => -y (.inl i.rev)) (fun j => y (.inr j))

@[simp] theorem axes_axes (y : Index b k → V) : axes (axes y) = y := by
  funext i
  cases i <;> simp [axes]

theorem sum_axes (m : Index b k → ℤ) (y : Index b k → V) :
    ∑ j, axes m j • axes y j = ∑ j, m j • y j := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  simp only [axes, Sum.elim_inl, neg_smul, smul_neg, neg_neg]
  exact Equiv.sum_comp (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Fin b.val ≃ Fin b.val)
    (fun i => m (.inl i) • y (.inl i))

theorem coefficient (c : Coordinate b k) :
    Valuations.coefficient c.reversed = axes (Valuations.coefficient c) := by
  have rev (i j : Fin b.val) : i.rev = j ↔ i = j.rev := by
    constructor <;> intro h <;> subst_vars <;> simp
  funext j
  cases c <;> cases j <;>
    simp [Coordinate.reversed, Valuations.coefficient, axes, Pi.single_apply, rev] <;>
    split <;> simp

variable (labels : Fin N → Coordinate b k) (e : Fin k → ℝ)

def relabel (i : Fin N) := (labels i).reversed

theorem exponent_eq : exponent (relabel labels) e = exponent labels e := by
  funext i
  simp only [exponent, relabel, Coordinate.reversed_weight, neg_zero]

theorem wings_eq : wings (relabel labels) = -wings labels := by
  funext i
  exact (labels i).reversed_wing

theorem linearValues (u v : ℤ) :
    axes (FlagRanks.linearValues labels e u v) = FlagRanks.linearValues labels e u (-v) := by
  funext j
  cases j with
  | inr j => rfl
  | inl i =>
    have h := Coordinate.reversed_weight e 0 (.pos i)
    simp only [Coordinate.reversed, Coordinate.weight, neg_zero] at h
    have hi := congrArg Complex.re (neg_eq_iff_eq_neg.mp h)
    simp only [Complex.neg_re] at hi
    simp only [axes, Sum.elim_inl, FlagRanks.linearValues, Coordinate.weight, hi, rank_neg]
    ring

end Reversal

namespace FlagRanks
open Reversal
variable {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}

/-- Change the character chart, keeping the same physical order. -/
def relabeled (R : FlagRanks labels s) : FlagRanks (relabel labels) s where
  values := axes R.values
  weight i := by
    simp only [relabel, Reversal.coefficient]
    have h := sum_axes R.values (Valuations.coefficient (labels i))
    simp only [zsmul_eq_mul, Int.cast_id] at h
    exact h.trans (R.weight i)
  separates i j h := congrArg Coordinate.reversed (R.separates i j h)

/-- Two physical flag orders related by the signed permutation of
block cocharacters. -/
structure Pair (labels : Fin N → Coordinate b k) (s t : Fin N → ℤ) where
  source : FlagRanks labels s
  target : FlagRanks labels t
  transport : target.values = axes source.values

namespace Pair
variable (labels : Fin N → Coordinate b k) (e : Fin k → ℝ)
  (pos : ∀ j, 0 < e j) (inj : Function.Injective e)

local notation "x₀" => exponent labels e
local notation "a₀" => wings labels

private noncomputable def build (u v : ℤ) (R : FlagRanks labels s) (S : FlagRanks labels t)
    (hv : R.values = FlagRanks.linearValues labels e u v)
    (ht : ∀ i, t i = u * coarse x₀ i + (-v) * a₀ i) : Pair labels s t where
  source := R
  target := {
    values := axes R.values
    weight i := by rw [hv, Reversal.linearValues, values_pair, ht]
    separates := S.separates }
  transport := rfl

noncomputable def sorted :
    Pair labels (BlockOrders.sorted x₀ a₀) (BlockOrders.sorted x₀ (-a₀)) :=
  build labels e 3 1 (FlagRanks.sorted labels e a₀ (.inl rfl) pos inj (.inl rfl))
    (FlagRanks.sorted labels e (-a₀) (.inr rfl) pos inj (.inr rfl))
    (by change FlagRanks.linearValues labels e 3 (if a₀ = a₀ then 1 else -1) = _
        simp)
    (fun i => by simp [BlockOrders.sorted])

noncomputable def middle :
    Pair labels (BlockOrders.middle x₀ a₀) (BlockOrders.middle x₀ (-a₀)) :=
  build labels e 1 (2 * (N : ℤ) + 1) (FlagRanks.middle labels e a₀ pos inj (.inl rfl))
    (FlagRanks.middle labels e (-a₀) pos inj (.inr rfl))
    (by change FlagRanks.linearValues labels e 1
          (if a₀ = a₀ then (2 * (N : ℤ) + 1) else -(2 * (N : ℤ) + 1)) = _
        simp)
    (fun i => by simp only [BlockOrders.middle, Pi.neg_apply]; ring)

noncomputable def bottom :
    Pair labels (BlockOrders.bottom x₀ a₀) (BlockOrders.bottom x₀ (-a₀)) :=
  build labels e (-1) (2 * (N : ℤ) + 1) (FlagRanks.bottom labels e a₀ pos inj (.inl rfl))
    (FlagRanks.bottom labels e (-a₀) pos inj (.inr rfl))
    (by change FlagRanks.linearValues labels e (-1)
          (if a₀ = a₀ then (2 * (N : ℤ) + 1) else -(2 * (N : ℤ) + 1)) = _
        simp)
    (fun i => by simp only [BlockOrders.bottom, Pi.neg_apply]; ring)

end Pair
end FlagRanks
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
