import Langlands.BaseChange.RotationCosetTables
import Langlands.Group.GL.OneBlockShape

/-!
# Tables with scaled row sums and equal column sums

In the proof of Waldspurger's Lemma V 11, formula (1), the contributing
tables in `M(r α, (s)^r)` have entries at most one. There is one such table
if `α` consists of singleton blocks and none otherwise.
-/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear RotationCosetTables MinimalRepresentativeTables
  CuspidalSupport.LeviAdmissibility

private theorem eq_singletons_of_size_eq_one {s : ℕ} (α : BlockShape s)
    (h : ∀ i, α.size i = 1) : α = BlockShape.singletons s := by
  have hlen : α.length = s := by
    simpa only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      using α.sum_eq
  cases α with
  | mk length size positive sum_eq =>
    dsimp only at hlen
    subst length
    have hsize : size = fun _ => 1 := funext h
    subst size
    rfl

open Classical in
/-- **Table count in the proof of Waldspurger's V 11(1).** For `r, s > 0`
and a block shape `α` of `s`, the number of tables with row sums given by
`r α`, with `r` column sums all equal to `s`, and with entries at most `1`
is `1` when `α` has all parts `1` and `0` otherwise. -/
def RotationTraceTableCountStatement : Prop :=
  ∀ (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (α : BlockShape s),
    (Finset.univ.filter (fun a : Tables (scaleShape α r (r * s) rfl hr)
      (repeatShape (oneBlock s hs) r (r * s) rfl) => ∀ i j, a.1 i j ≤ 1)).card =
      if α = BlockShape.singletons s then 1 else 0

theorem rotationTraceTableCount : RotationTraceTableCountStatement := by
  classical
  intro r s hr hs α
  let X := scaleShape α r (r * s) rfl hr
  let Y := repeatShape (oneBlock s hs) r (r * s) rfl
  let C := Finset.univ.filter (fun a : Tables X Y => ∀ i j, a.1 i j ≤ 1)
  have hYL : Y.length = r := by simp [Y, oneBlock]
  have hYS (j : Fin Y.length) : Y.size j = s := rfl
  change C.card = if α = BlockShape.singletons s then 1 else 0
  by_cases hα : α = BlockShape.singletons s
  · rw [ite_eq_left hα, Finset.card_eq_one]
    have hXL : X.length = s := congrArg BlockShape.length hα
    have hXS (i : Fin X.length) : X.size i = r := by
      change r * α.size i = r
      have hsize : ∀ j, α.size j = 1 := by rw [hα]; exact fun _ => rfl
      exact (congrArg (fun b : ℕ => r * b) (hsize i)).trans (mul_one r)
    let a : Tables X Y := ⟨fun _ _ => 1, fun i => by simp [hYL, hXS],
      fun j => by simp [hXL, hYS]⟩
    refine ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => le_rfl⟩
    · intro b hb
      have hle := (Finset.mem_filter.mp hb).2
      refine Subtype.ext (funext fun i => funext fun j => ?_)
      have hsum : ∑ j : Fin Y.length, b.1 i j = ∑ _j : Fin Y.length, 1 := by
        rw [b.2.1, hXS]
        simp [hYL]
      exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle i j)).mp hsum j (Finset.mem_univ j)
  · rw [ite_eq_right hα, Finset.card_eq_zero]
    refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha => hα ?_
    apply eq_singletons_of_size_eq_one
    intro i
    have hle := (Finset.mem_filter.mp ha).2
    have hrow : r * α.size i ≤ r * 1 := calc
      r * α.size i = ∑ j : Fin Y.length, a.1 i j := (a.2.1 i).symm
      _ ≤ ∑ _j : Fin Y.length, 1 := Finset.sum_le_sum fun j _ => hle i j
      _ = r * 1 := by simp [hYL]
    exact le_antisymm (Nat.le_of_mul_le_mul_left hrow hr) (α.positive i)

end Langlands.BaseChange
