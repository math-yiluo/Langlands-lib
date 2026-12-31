import Langlands.Representation.CuspidalInduction.Linked
/-! Iteration at the attained minimum, continued constantly at a
discrete stage. The schedule certificate records every earlier depth. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T}

structure Phase (D : Geometry G T) (π : Representation κ G V) where
  now : ℝ≥0
  past : List ℝ≥0
  stage : Stage D π now past
  valid : Schedule (depth π D.K) now past

namespace Phase
variable  [ContinuousConstSMul G T]
    {proper : Set (Subgroup G)} (laws : Laws κ D proper) (cus : Vanishes π proper)
    (F : Phase D π)

def lower (laws : Laws κ D proper) (cus : Vanishes π proper) (F : Phase D π) (pos : 0 < F.stage.dim) : Phase D π :=
  ⟨_,_,F.stage.nextStage laws cus F.valid pos,F.stage.next_schedule laws cus F.valid pos⟩

def tick (laws : Laws κ D proper) (cus : Vanishes π proper) (F : Phase D π) : Phase D π :=
  if h : 0 < F.stage.dim then F.lower laws cus h else F

theorem tick_pos (h : 0 < F.stage.dim) : F.tick laws cus = F.lower laws cus h :=
  by unfold tick; simp [h]

theorem stop (h : F.stage.dim = 0) : F.tick laws cus = F :=
  by unfold tick; simp [h]

theorem strict (h : 0 < F.stage.dim) :
    (F.tick laws cus).now < F.now ∧ (F.tick laws cus).stage.dim < F.stage.dim := by
  rw [F.tick_pos laws cus h]
  exact ⟨(F.stage.least laws cus F.valid h).1.1,F.stage.drop laws cus F.valid h⟩

theorem minimal (h : 0 < F.stage.dim) :
    IsLeast F.stage.cut.levels (F.tick laws cus).now := by
  rw [F.tick_pos laws cus h]
  exact F.stage.least laws cus F.valid h

theorem refines : Refines F.stage.P (F.tick laws cus).stage.P := by
  rcases Nat.eq_zero_or_pos F.stage.dim with z|p
  · rw [F.stop laws cus z]
    exact ⟨F.stage.consistent.idem,F.stage.consistent.idem⟩
  rw [F.tick_pos laws cus p]
  exact F.stage.refines laws cus F.valid p

omit [ContinuousConstSMul G T] in
include laws cus in
theorem zero_level (h : F.now = 0) : F.stage.dim = 0 := by
  by_contra ne
  exact (F.stage.positive laws cus F.valid (Nat.pos_of_ne_zero ne)).ne' h

def run (n : ℕ) := (tick laws cus)^[n] F

theorem run_zero : F.run laws cus 0 = F := rfl

theorem run_succ (n : ℕ) :
    F.run laws cus (n+1) = (F.run laws cus n).tick laws cus :=
  Function.iterate_succ_apply' _ _ _

def start (D : Geometry G T) (units : D.InvertibleLevels κ) (smooth : IsSmooth π)
    (minimum : IsLeast (depths π D.K) (depth π D.K))
    (adm : ∀ x, FiniteDimensional κ (fixedVectors π (D.K x (depth π D.K)))) :
    Phase D π :=
  ⟨depth π D.K,[],Stage.initial D units smooth minimum adm,Schedule.start⟩

end Phase
end CuspidalInduction
