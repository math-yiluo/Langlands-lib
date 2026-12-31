import Langlands.Representation.CuspidalInduction.Advance

/-! Actual termination is measured by the natural number attached to
the support, never by recursion on the ordered field of depths. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v

inductive Schedule (r : ℝ≥0) : ℝ≥0 → List ℝ≥0 → Prop where
  | start : Schedule r r []
  | lower {b s l} : Schedule r b l → s < b → Schedule r s (b :: l)

theorem Schedule.bound {r b l} (h : Schedule r b l) : b ≤ r := by
  induction h with
  | start => exact le_rfl
  | lower _ hs ih => exact hs.le.trans ih

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]

/-- The geometric tasks left after the algebraic reduction. Exits are
only needed at zero. At positive levels a suitable line and transverse
flat data suffice. Neither field asks for a new consistent system. -/
structure Laws (κ : Type uk) [Field κ] (D : Geometry G T) (proper : Set (Subgroup G)) : Prop where
  cut : ∀ {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {b l} (F : Stage D π b l), Schedule (depth π D.K) b l → 0 < F.dim → 0 < b →
    F.StepData
  exits : ∀ {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {l} (F : Stage D π 0 l), Schedule (depth π D.K) 0 l → 0 < F.dim →
    (D.grid 0 l).C.Exits F.top D.seg (Function.support F.P) proper

def Vanishes {V : Type*} [AddCommGroup V] [Module κ V] (π : Representation κ G V)
    (proper : Set (Subgroup G)) : Prop :=
  ∀ U ∈ proper, Subsingleton (Jacquet.Coinvariants π U)

namespace Stage
variable 
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {proper : Set (Subgroup G)} {b : ℝ≥0} {l : List ℝ≥0}
    (F : Stage D π b l) (laws : Laws κ D proper) (cus : Vanishes π proper)
    (past : Schedule (depth π D.K) b l) (pos : 0 < F.dim)

include F laws cus past pos in
theorem positive : 0 < b := by
  by_contra! hn
  have zero : b = 0 := bot_unique hn
  subst b
  exact pos.ne' (F.no_positive cus (laws.exits F past pos))

variable [ContinuousConstSMul G T]

include laws cus past pos in
theorem least : IsLeast F.cut.levels F.cut.first :=
  F.minimum pos (laws.cut F past pos (F.positive laws cus past pos)) (F.positive laws cus past pos)

def nextStage (laws : Laws κ D proper) (cus : Vanishes π proper)
    (past : Schedule (depth π D.K) b l) (pos : 0 < F.dim) : Stage D π F.cut.first (b :: l) :=
  F.advance pos (laws.cut F past pos (F.positive laws cus past pos)) (F.least laws cus past pos).1

theorem next_dim :
    (F.nextStage laws cus past pos).dim =
      (D.grid F.cut.first (b :: l)).A.dim (F.cut.active F.cut.first) := by
  have e := F.cut.support_eq (F.least laws cus past pos).1.1
  exact congrArg (D.grid F.cut.first (b :: l)).A.dim e

include laws cus past pos in
theorem next_schedule : Schedule (depth π D.K) F.cut.first (b :: l) :=
  past.lower (F.least laws cus past pos).1.1

theorem ends_at_zero (z : F.cut.first = 0) : (F.nextStage laws cus past pos).dim = 0 := by
  by_contra hn
  exact (Stage.positive _ laws cus (F.next_schedule laws cus past pos)
    (Nat.pos_of_ne_zero hn)).ne' z

theorem drop : (F.nextStage laws cus past pos).dim < F.dim := by
  rcases eq_or_lt_of_le (show 0 ≤ F.cut.first from bot_le) with z|nz
  · rwa [F.ends_at_zero laws cus past pos z.symm]
  have h := F.least laws cus past pos
  have data := laws.cut F past pos (F.positive laws cus past pos)
  rw [F.next_dim]
  exact F.cut.positive_drop (F.cut_tops pos) h nz (D.refines b l _ h.1.1)
    (data.newMove _ nz h.1.1)

include laws cus past pos in
theorem above_dim {s : ℝ≥0} (st : F.cut.first < s) (hb : s < b) :
    (D.grid s (b :: l)).A.dim (F.cut.active s) = F.dim :=
  F.cut.dim_above _ _ (F.cut_tops pos) (D.refines b l s hb) (F.least laws cus past pos) st hb

theorem refines : Refines F.P (F.nextStage laws cus past pos).P :=
  F.cut.refines (F.least laws cus past pos).1.1

end Stage
end CuspidalInduction
