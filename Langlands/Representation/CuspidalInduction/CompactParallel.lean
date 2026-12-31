import Langlands.Representation.CuspidalInduction.CompactLinked
/-! Compact intertwining identifies the depths, histories, dimensions
and projectors through the entire recursion, including stationary steps. -/
noncomputable section
namespace CuspidalInduction.Phase
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    
    {T : Type v} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type (max u uk)} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}
    {D : Geometry G T} {proper : Set (Subgroup G)}
    {F : Phase D π} {B : Phase D σ} {a : CompactEquiv π σ}

structure CompactParallel (F : Phase D π) (B : Phase D σ) (a : CompactEquiv π σ) : Prop where
  now : F.now = B.now
  past : F.past = B.past
  act : ∀ x v, a.lin (F.stage.P x v) = B.stage.P x (a.lin v)

namespace CompactParallel
variable (laws : Laws κ D proper) (cus : Vanishes π proper) (cus' : Vanishes σ proper)
    (link : F.CompactParallel B a)

omit [ContinuousConstSMul G T]  in
include link in
theorem dim : F.stage.dim = B.stage.dim := by
  rcases F with ⟨b,l,F,_⟩
  rcases B with ⟨b',l',B,_⟩
  rcases link with ⟨e,j,h⟩
  change b = b' at e
  change l = l' at j
  subst b';subst l'
  exact Stage.CompactLinked.dim (show F.CompactLinked B a from h)

include link in
theorem lower (h : 0 < F.stage.dim) (k : 0 < B.stage.dim) :
    (F.lower laws cus h).CompactParallel (B.lower laws cus' k) a := by
  rcases F with ⟨b,l,F,p⟩
  rcases B with ⟨b',l',B,p'⟩
  rcases link with ⟨e,j,t⟩
  change b = b' at e
  change l = l' at j
  subst b';subst l'
  have same : F.CompactLinked B a := t
  exact ⟨same.first,rfl,same.commute (F.least laws cus p h).1.1
    (B.least laws cus' p' k).1.1 same.first⟩

include link in
theorem tick : (F.tick laws cus).CompactParallel (B.tick laws cus') a := by
  rcases Nat.eq_zero_or_pos F.stage.dim with z|p
  · rw [F.stop laws cus z,B.stop laws cus' (link.dim.symm.trans z)]
    exact link
  have q := p.trans_eq link.dim
  rw [F.tick_pos laws cus p,B.tick_pos laws cus' q]
  exact link.lower laws cus cus' p q

include link in
theorem run (n : ℕ) : (F.run laws cus n).CompactParallel (B.run laws cus' n) a := by
  induction n with
  | zero => exact link
  | succ i ih =>
    rw [run_succ,run_succ]
    exact ih.tick laws cus cus'

end CompactParallel

omit [ContinuousConstSMul G T] in
theorem start_compact (D : Geometry G T) (units : D.InvertibleLevels κ) (s : IsSmooth π) (t : IsSmooth σ)
    (min : IsLeast (depths π D.K) (depth π D.K)) (min' : IsLeast (depths σ D.K) (depth σ D.K))
    (adm : ∀ x, FiniteDimensional κ (fixedVectors π (D.K x (depth π D.K))))
    (adm' : ∀ x, FiniteDimensional κ (fixedVectors σ (D.K x (depth σ D.K))))
    (a : CompactEquiv π σ) : (start D units s min adm).CompactParallel (start D units t min' adm') a := by
  have eq := a.depth_eq D.K D.compact
  refine ⟨eq,rfl,?_⟩
  intro x v
  change a.lin ((D.groupAt units (depth π D.K) x).avg s v) =
    (D.groupAt units (depth σ D.K) x).avg t (a.lin v)
  rw [eq]
  exact a.avg s t (D.groupAt units _ x) v

end CuspidalInduction.Phase
