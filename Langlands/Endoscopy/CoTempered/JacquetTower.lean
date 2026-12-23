import Langlands.Endoscopy.CoTempered.StarJacquetAction
import Langlands.Endoscopy.CoTempered.StarPacketB
import Langlands.Endoscopy.CoTempered.GoodPartKeys

/-! # Classical families of iterated Jacquet derivatives -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
open scoped Classical
universe t v k i g r o w u

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]

/-- The parabolics of a Witt tower and the multiplicity interpretation of the
operators of a given Jacquet table. -/
structure JacquetTable.Realization (T : JacquetTable B W) (E : Type u) [Field E]
    [TopologicalSpace E] where
  data : TableJacquetData B E W
  tower : data.Tower
  actual : data.Actual T.jac

theorem RankChange.trans {G H J : Index (Quadratic V)} (a : RankChange G H)
    (b : RankChange H J) : RankChange G J := by
  obtain ⟨h,m,hm⟩ := a
  obtain ⟨h',n,hn⟩ := b
  refine ⟨?_,m+n,by omega⟩
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

omit [DecidableEq W] in
/-- Intermediate constituents need not belong to the tempered packets. -/
theorem TableJacquetData.Tower.rankChange {D : TableJacquetData B E W}
    (tower : D.Tower) {ρ : W} {G H : B.C.G} {n : ℕ} (h : D.Reaches ρ G n H) :
    RankChange (B.index G) (B.index H) := by
  induction n generalizing H with
  | zero =>
    change G = H at h
    subst H
    exact ⟨by cases B.index G <;> simp [Index.SameFamily],0,by simp⟩
  | succ n ih =>
    obtain ⟨M,hm,hl⟩ := h
    exact (ih hm).trans ⟨tower.family _ _ _ hl,D.rank ρ,tower.degree _ _ _ hl⟩

namespace JacquetTable.Realization
variable {T : JacquetTable B W} (R : T.Realization E)
    {σ τ : TableOcc B} {ρ : W} {d n : ℕ}

include R in
/-- A nonzero factorial coefficient detects a route on the ambient groups,
including the order-zero route when the two occurrences coincide. -/
theorem single (hit : T.spectrum.single ρ d σ n = some τ) : RankChange σ.key.G τ.key.G := by
  have h : T.spectrum.power ρ d σ n (T.spectrum.code τ) ≠ 0 := by
    rw [(T.spectrum.single_eq_some_iff ..).mp hit, Finsupp.single_eq_same]
    exact Nat.factorial_ne_zero _
  have r := R.tower.rankChange (R.actual.reaches ρ d σ.code n τ.code h)
  change RankChange (B.index (B.P σ.key).group) (B.index (B.P τ.key).group) at r
  rwa [B.group_eq, B.group_eq] at r

include R in
/-- Full derivatives, with the count recomputed after each shortening. -/
theorem ascend (hit : T.system.ascend ρ d σ n = some τ) : RankChange σ.key.G τ.key.G := by
  induction n generalizing τ with
  | zero => exact R.single (n := (σ.param T.L).count (ρ,d)) (ρ := ρ) (d := d) hit
  | succ n ih =>
    change (T.system.ascend ρ d σ n).bind (T.system.deriv ρ (d+2*(n+1))) = some τ at hit
    obtain ⟨ν,hν,hτ⟩ := Option.bind_eq_some_iff.mp hit
    exact (ih hν).trans (R.single (ρ := ρ) (d := d+2*(n+1))
      (n := (ν.param T.L).count (ρ,d+2*(n+1))) hτ)

include R in
/-- The previous power uses one less than the source multiplicity. -/
theorem prev (hit : T.spectrum.prev ρ d σ = some τ) : RankChange σ.key.G τ.key.G :=
  R.single (ρ := ρ) (d := d) (n := (σ.param T.L).count (ρ,d)-1) hit

end JacquetTable.Realization
end Langlands.Endoscopy.CoTempered
