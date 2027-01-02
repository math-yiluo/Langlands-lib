import Langlands.Representation.CuspidalInduction.PureSystem.Cut
import Langlands.Representation.CuspidalInduction.PureSystem.Across
import Langlands.Representation.CuspidalInduction.LocalCenter.Float

/-! The finite system of purified classes on the new grid. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s : ℝ≥0} {l : List ℝ≥0}

omit [IsTopologicalGroup G] in
private theorem fixed_move {g : G} {K J U W : Subgroup G} {c : MovesGroup g K J}
    {M : S κ K} {N : S κ J} {a : M ≃ₗ[κ] N} (h : Conj c M N a) (u : MovesGroup g U W)
    (o : Occurs M.representation (U.subgroupOf K)) : Occurs N.representation (W.subgroupOf J) := by
  obtain ⟨x,nz,fix⟩ := o
  refine ⟨a x,a.map_ne_zero_iff.mpr nz,fun j => ?_⟩
  exact (h.rev j.val x).symm.trans (congrArg a (fix ⟨_,(u.inv _).mp j.property⟩))

namespace System
variable (e : System D κ b l) (uK : D.InvertibleLevels κ) (hs : s < b) (n : ℕ)

theorem pureAt_le_float (x : T) : e.pureAt hs n x ≤ (e.floatLT uK hs).atPoint x := by
  rintro M ⟨y,_,i,k,_⟩
  have a := Sel.up_mono (e.face i) (fixed_in_cell D hs i).choose_spec.2.1 k
  rw [Sel.up_trans _ _ _ (uK y b)] at a
  exact a

variable [ContinuousConstSMul G T]

private theorem move_imp {g : G} {x z : T} (h : g • x = z)
    {c : MovesGroup g (D.K x s) (D.K z s)} {M : S κ (D.K x s)} {N : S κ (D.K z s)}
    {a : M ≃ₗ[κ] N} (t : Conj c M N a) (k : (e.pureAt hs n x).keep M) :
    (e.pureAt hs n z).keep N := by
  subst z
  obtain ⟨y,gy,i,sel,F,hF,p,q⟩ := k
  obtain ⟨B,hB,u,w⟩ := (D.grid b l).moves g y F hF
  have j : (D.grid b l).A.face (g • x) (g • y) :=
    (show Set.MapsTo (fun z => g • z) ((D.grid b l).A.cell y) ((D.grid b l).A.cell (g • y))
      from fun z hz => ((D.grid b l).cells g y z).mp hz).closure (continuous_const_smul g) i
  exact ⟨g • y,((D.grid b l).rank g y).trans gy,j,
    Sel.Moves.up_imp (e.equiv g y) (fixed_in_cell D hs i).choose_spec.2.1
      (fixed_in_cell D hs j).choose_spec.2.1 t sel,
    B,hB,fixed_move t u p,fixed_move t w q⟩

theorem pureAt_moves (g : G) (x : T) :
    Sel.Moves (D.conj g x s) (e.pureAt hs n x) (e.pureAt hs n (g • x)) :=
  fun t => ⟨e.move_imp hs n rfl t,e.move_imp hs n (inv_smul_smul g x) t.symm⟩

variable [T2Space G] [TotallyDisconnectedSpace G]
  (planes : PlaneFacts D) (whole : (D.grid b l).A.WholeFaces)

include planes whole uK in
theorem pureAt_face {x y : T} (i : (D.grid s (b :: l)).A.face x y) :
    e.pureAt hs n y ≤ (e.pureAt hs n x).up (D.nested s (b :: l) i) := by
  intro M k
  have sm := (e.pureAt hs n y).simple k
  obtain ⟨X,⟨A,ha,⟨j⟩⟩,_⟩ := simultaneous_copies (uK y s) (uK y s)
    (D.isOpen y s) (D.isOpen y s) sm sm
  let P := fun z => (e.pureAt hs n z).onRestriction (uK z s) X.isSmooth
  have c : Central (X.representation.comp (D.K y s).subtype) (P x) := by
    rw [show P x = (e.cutAtGrade uK X.isSmooth n).purified hs x from
      e.evaluate uK X.isSmooth n planes hs x]
    let C := e.cutAtGrade uK X.isSmooth n
    apply Central.enlarge (D.nested s (b :: l) i) (C.central_new hs x)
    intro g v
    have eq := C.equiv_new hs g.val x v
    rw [MulAction.mem_stabilizer_iff.mp (face_stabilizes i g.property)] at eq
    exact eq
  apply Sel.iso _ j.symm
  apply ((e.pureAt hs n x).up_atom_iff X.isSmooth (uK x s) A _ c ha).mpr
  have sub := ((e.pureAt hs n y).atom_iff X.isSmooth (uK y s) A ha).mp ((e.pureAt hs n y).iso j k)
  intro v hv
  obtain ⟨w,rfl⟩ := sub hv
  exact ⟨_,(e.evaluated_face uK X.isSmooth n planes whole hs i w).1⟩

/-- Purification at an old grade, on the grid formed by adjoining the new cut. -/
def purify (planes : PlaneFacts D) (whole : (D.grid b l).A.WholeFaces)
    (hs : s < b) (n : ℕ) : System D κ s (b :: l) where
  atPoint := e.pureAt hs n
  equiv := e.pureAt_moves hs n
  face := e.pureAt_face uK hs n planes whole
  finite x := ((e.floatLT uK hs).finite x).mono (e.pureAt_le_float uK hs n x)

theorem purify_le (x : T) :
    (e.purify uK planes whole hs n).atPoint x ≤ (e.floatLT uK hs).atPoint x :=
  e.pureAt_le_float uK hs n x

theorem purify_support_le : (e.purify uK planes whole hs n).support ⊆ e.oldStar n :=
  e.support_pureAt_le hs n

variable {e uK n}

theorem PurePropagation.purify (p : e.PurePropagation uK) (hn : 0 < n) :
    (e.purify uK planes whole hs n).PurePropagation uK :=
  fun x _ => p.pureAt_family planes hs hn x

theorem PurePropagation.purify_support (p : e.PurePropagation uK) (hn : 0 < n) :
    (e.purify uK planes whole hs n).support = e.oldStar n :=
  p.support_pureAt planes hs hn

end System
end CuspidalInduction.LocalCenter
