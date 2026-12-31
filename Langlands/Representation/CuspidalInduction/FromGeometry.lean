import Langlands.Representation.CuspidalInduction.ParallelPhases
/-! The recursion constructed from the geometric hypotheses yields
the actual inclusion-induced compact induction isomorphism and one
simultaneous orbit assignment. No sequence of projections is supplied. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    
    {T : Type v} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T]
    {D : Geometry G T} {proper : Set (Subgroup G)}

namespace Phase
variable (units : D.InvertibleLevels κ) (laws : Laws κ D proper) (A : S κ G)
    (cus : Vanishes A.representation proper)
    (min : IsLeast (depths A.representation D.K) (depth A.representation D.K))
    (adm : ∀ x, FiniteDimensional κ (fixedVectors A.representation (D.K x (depth A.representation D.K))))

def sequence (n : ℕ) := (start D units A.isSmooth min adm).run laws cus n

def chain : Refinements A D.seg D.K where
  P n := (sequence units laws A cus min adm n).stage.P
  dim n := (sequence units laws A cus min adm n).stage.dim
  nonzero n := (sequence units laws A cus min adm n).stage.live
  equivariant n := (sequence units laws A cus min adm n).stage.equiv
  idem n := (sequence units laws A cus min adm n).stage.consistent.idem
  convex n := (sequence units laws A cus min adm n).stage.consistent.convex
  initial x := (Stage.initial_image D units A.isSmooth min adm x).le
  refines n := by
    unfold sequence
    rw [run_succ]
    exact ((run laws cus _ n).refines laws cus).stays
  drop n h := by
    unfold sequence
    rw [run_succ]
    exact ((run laws cus _ n).strict laws cus h).2
  stopped n h := by
    unfold sequence
    rw [run_succ,(run laws cus (start D units A.isSmooth min adm) n).stop laws cus h]
    exact ⟨h,rfl⟩
  vertices n h := (sequence units laws A cus min adm n).stage.zero_dim h

theorem chain_natural (B : S κ G) (cus' : Vanishes B.representation proper)
    (min' : IsLeast (depths B.representation D.K) (depth B.representation D.K))
    (adm' : ∀ x, FiniteDimensional κ (fixedVectors B.representation (D.K x (depth B.representation D.K))))
    (a : A.representation.Equiv B.representation) (n : ℕ) (x : T) (v : A) :
    a.toLinearEquiv ((chain units laws A cus min adm).P n x v) =
      (chain units laws B cus' min' adm').P n x (a.toLinearEquiv v) :=
  ((start_parallel D units A.isSmooth B.isSmooth min min' adm adm' a).run laws cus cus' n).act x v

end Phase

theorem choice_of_geometry [Nonempty T] (units : D.InvertibleLevels κ) (laws : Laws κ D proper)
    (C : S κ G → Prop) (irr : ∀ A, C A → A.IsIrreducible)
    (cus : ∀ A, C A → Vanishes A.representation proper)
    (adm : ∀ A, C A → ∀ x, FiniteDimensional κ
      (fixedVectors A.representation (D.K x (depth A.representation D.K)))) :
    NaturalChoice D.K C := by
  have min (A : S κ G) (h : C A) : IsLeast (depths A.representation D.K) (depth A.representation D.K) := by
    let _ := Blocks.nontrivial (irr A h)
    exact D.depth_min A.isSmooth
  exact naturalChoice_of_refinements D.arcs C irr min D.openStab adm
    (fun A h => Phase.chain units laws A (cus A h) (min A h) (adm A h))
    (fun A B h k => Phase.chain_natural units laws A (cus A h) (min A h) (adm A h)
      B (cus B k) (min B k) (adm B k))

end CuspidalInduction
