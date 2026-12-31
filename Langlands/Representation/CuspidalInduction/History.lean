import Langlands.Representation.CuspidalInduction.ExtraDepths
import Langlands.Representation.CuspidalInduction.CompactParallel
import Langlands.Representation.CuspidalInduction.Reindex

/-! Proposition 12.1 on arbitrary carriers. Every history records an actual
model, the initial averages and each purification. Neither the choice of model
nor any agreement of extra cuts is required for the comparison. -/
noncomputable section
namespace CuspidalInduction
open Langlands
open scoped NNReal
universe k u t w z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type t} [TopologicalSpace T] [MulAction G T]
    {A : SmoothRep.{k,u,w} κ G} {B : SmoothRep.{k,u,z} κ G} {D : Geometry G T}

structure History (D : Geometry G T) (A : SmoothRep.{k,u,w} κ G) where
  M : Model A.representation
  data : ℕ → StageData D M.obj.representation
  depth0 : (data 0).now = depth M.obj.representation D.K
  first : ∀ x, (data 0).stage.P x =
    (D.groupAt (data 0).stage.units (depth M.obj.representation D.K) x).avg M.obj.isSmooth
  next : ∀ n, (data n).Next (data (n+1))

namespace History
variable (H : History D A) (J : History D B)

def P (n : ℕ) (x : T) : Module.End κ A :=
  H.M.iso.toLinearEquiv.symm.toLinearMap.comp
    (((H.data n).stage.P x).comp H.M.iso.toLinearEquiv.toLinearMap)

theorem parallel (ret : D.Retains) (a : CompactEquiv A.representation B.representation) (n : ℕ) :
    (H.data n).now = (J.data n).now ∧
    (H.data n).stage.dim = (J.data n).stage.dim ∧
    (H.data n).stage.cut.levels = (J.data n).stage.cut.levels ∧
    ∀ x v, a.lin (H.P n x v) = J.P n x (a.lin v) := by
  let b := ((CompactEquiv.ofEquiv H.M.iso.symm).trans a).trans (CompactEquiv.ofEquiv J.M.iso)
  have e := b.depth_eq D.K D.compact
  have start : (H.data 0).Linked (J.data 0) b := by
    refine ⟨H.depth0.trans (e.trans J.depth0.symm),?_⟩
    intro x v
    rw [H.first,J.first,e]
    exact b.avg _ _ _ _
  have link := StageData.parallel ret H.data J.data start H.next J.next n
  obtain ⟨dim,lv,_⟩ := link.compare ret
  refine ⟨link.1,dim,lv,?_⟩
  intro x v
  apply J.M.iso.toLinearEquiv.injective
  have he : b.lin (H.M.iso.toLinearEquiv v) = J.M.iso.toLinearEquiv (a.lin v) := by
    change J.M.iso.toLinearEquiv (a.lin (H.M.iso.toLinearEquiv.symm (H.M.iso.toLinearEquiv v))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine (link.2 x (H.M.iso.toLinearEquiv v)).trans ?_
  rw [he]
  exact (J.M.iso.toLinearEquiv.apply_symm_apply _).symm

theorem natural (ret : D.Retains) (a : A.representation.Equiv B.representation) (n : ℕ) :
    (H.data n).now = (J.data n).now ∧
    (H.data n).stage.dim = (J.data n).stage.dim ∧
    ∀ x v, a.toLinearEquiv (H.P n x v) = J.P n x (a.toLinearEquiv v) := by
  obtain ⟨e,d,_,p⟩ := H.parallel J ret (CompactEquiv.ofEquiv a) n
  exact ⟨e,d,p⟩

theorem exists_with [Nonempty T] [ContinuousConstSMul G T]
    (ret : D.Retains) (units : D.InvertibleLevels κ) {proper : Set (Subgroup G)}
    (laws : Laws κ D proper) (irr : A.IsIrreducible)
    (cus : Cover.Vanishes A.representation proper) (adm : IsAdmissible A.representation)
    (extra : ℕ → List ℝ≥0) :
    ∃ (F : History D A) (R : Refinements A D.seg D.K), F.P = R.P ∧
      ∀ n, (F.data n).stage.dim = R.dim n ∧
        ∃ past, Schedule (depth A.representation D.K) (F.data n).now past ∧
          (F.data n).cuts = past ++ extra n := by
  let M := model A.isSmooth irr
  let _ := Blocks.nontrivial (map_irred M.iso irr)
  have min := D.depth_min M.obj.isSmooth
  have fin (x : T) : FiniteDimensional κ
      (fixedVectors M.obj.representation (D.K x (depth M.obj.representation D.K))) :=
    map_finite M.iso (adm.2 ⟨_,D.isOpen x _⟩)
  have van : Vanishes M.obj.representation proper := cus.map M.iso
  let F := Phase.start D units M.obj.isSmooth min fin
  let Q := fun n => (F.run laws van n).withCuts ret (extra n)
  have next (n : ℕ) : (Q n).Next (Q (n+1)) := by
    unfold Q
    rw [Phase.run_succ]
    exact Phase.withCuts_next _ _ _ _ _ _
  let H : History D A := ⟨M,Q,rfl,fun _ => rfl,next⟩
  let R := Phase.chain units laws M.obj van min fin
  refine ⟨H,R.reindex M.iso,rfl,fun n => ⟨(F.run laws van n).withCuts_dim ret (extra n),?_⟩⟩
  refine ⟨(F.run laws van n).past,?_,rfl⟩
  rw [depth_preserved M.iso]
  exact (F.run laws van n).valid

end History
end CuspidalInduction
