import Langlands.Endoscopy.Generic.EvenPrincipal

/-! # The rational lower shift for the even orthogonal Whittaker datum -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal
universe v

namespace EvenShift
variable {m : ℕ}

/-- Both coordinates in the binary plane have level `m`. -/
def level : Index m → ℕ
  | .inl (some i) => i.val
  | .inr (some i) => 2*m - i.val
  | _ => m

def left (i : Fin m) : Index m := .inl (some i)

/-- The successor of a left axis, ending at the first middle axis. -/
def next (i : Fin m) : Index m :=
  .inl (if h : i.val + 1 < m then some ⟨i.val + 1, h⟩ else none)

/-- The permutation of the axes determined by the rational Gram matrix. -/
def mirror : Index m → Index m
  | .inl (some i) => .inr (some i)
  | .inr (some i) => .inl (some i)
  | .inl none => .inl none
  | .inr none => .inr none

/-- The lower shift before the trace normalization. -/
def shift (m : ℕ) (F : Type*) [Field F] : Matrix (Index m) (Index m) F :=
  ∑ i : Fin m, (Matrix.single (next i) (left i) 1 -
    Matrix.single (mirror (left i)) (mirror (next i)) (if i.val + 1 < m then 1 else 2))

end EvenShift
open EvenShift

/-- The trace-dual point of the pinned character is regular, has
degree one and has block lower triangular Lie centralizer. -/
def EvenShiftStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (d : Fˣ),
    ∃ x : lieSpace m d, x.val = (2 : F)⁻¹ • shift m F ∧
      IsNilpotent x.val ∧ x.val ^ (2*m) ≠ 0 ∧ EvenNegative.{v} m d x.val ∧
      (∀ i j, x.val i j ≠ 0 → level i = level j + 1) ∧
      (∀ z : lieSpace m d, lieTrace m d x z = ∑ i : Fin m, z.val (left i) (next i)) ∧
      (∀ z : lieSpace m d, Commute x.val z.val → ∀ i j, level i < level j → z.val i j = 0) ∧
      Module.finrank F (LinearMap.ker
        ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp
          (lieSpace m d).subtype)) = m + 1

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.EvenShiftStatement
