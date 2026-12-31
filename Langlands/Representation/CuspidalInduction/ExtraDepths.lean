import Langlands.Representation.CuspidalInduction.Recursion

/-! Existence of the recursion with any finite list of additional cuts
at each step, by transfer from the actual stage laws and valid schedule.
The trial used at the refined stage itself attains its least level. -/
noncomputable section
namespace CuspidalInduction.Phase
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {proper : Set (Subgroup G)}
    (ret : D.Retains) (F : Phase D π)

def withCuts (extra : List ℝ≥0) : StageData D π :=
  ⟨F.now,F.past ++ extra,F.stage.recut (ret _ _ _ (fun _ hx => List.mem_append.mpr (.inl hx)))⟩

theorem withCuts_dim (l : List ℝ≥0) : (F.withCuts ret l).stage.dim = F.stage.dim :=
  F.stage.dim_recut (ret _ _ (F.past ++ l) (fun _ hx => List.mem_append.mpr (.inl hx)))

variable  [ContinuousConstSMul G T]
    (laws : Laws κ D proper) (cus : Vanishes π proper)

theorem withCuts_next (l m : List ℝ≥0) :
    (F.withCuts ret l).Next ((F.tick laws cus).withCuts ret m) := by
  rcases Nat.eq_zero_or_pos F.stage.dim with z|pos
  · rw [F.stop laws cus z]
    exact Or.inl ⟨(F.withCuts_dim ret l).trans z,rfl,rfl⟩
  have sub := ret F.now F.past (F.past ++ l) (fun _ hx => List.mem_append.mpr (.inl hx))
  obtain ⟨lev,_,_,same⟩ := F.stage.equal_cuts (F.stage.recut sub) sub rfl
  have least := F.stage.least laws cus F.valid pos
  rw [F.tick_pos laws cus pos]
  exact Or.inr ⟨pos.trans_eq (F.withCuts_dim ret l).symm,
    (show IsLeast (F.stage.recut sub).cut.levels F.stage.cut.first by rw [← lev];exact least),
    least.1.1,same _ least.1.1⟩

include ret laws cus in
theorem extra_depths (extra : ℕ → List ℝ≥0) :
    ∃ P : ℕ → StageData D π,
      (∀ n, (P n).Next (P (n+1))) ∧
      ∀ n, (P n).now = (F.run laws cus n).now ∧
        (P n).cuts = (F.run laws cus n).past ++ extra n ∧
        (P n).stage.dim = (F.run laws cus n).stage.dim ∧
        (P n).stage.P = (F.run laws cus n).stage.P := by
  refine ⟨fun n => (F.run laws cus n).withCuts ret (extra n),?_,
    fun n => ⟨rfl,rfl,withCuts_dim _ _ _,rfl⟩⟩
  intro n
  simp only [run_succ]
  exact withCuts_next _ _ _ _ _ _

end CuspidalInduction.Phase
