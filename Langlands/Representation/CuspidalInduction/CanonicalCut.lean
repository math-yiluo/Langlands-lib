import Langlands.Representation.CuspidalInduction.Stage
/-! The index of a cut is a top cell together with any one offered
oriented flat. Local finiteness is required for cells only. -/
noncomputable section
namespace CuspidalInduction.Stage
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {b : ℝ≥0} {l : List ℝ≥0} (F : Stage D π b l)

abbrev Index := Σ c : F.top, ↥((D.grid b l).C.offers c.val)

def base (c : F.top) : T := c.property.choose

theorem base_spec (c : F.top) : F.P (F.base c) ≠ 0 ∧
    (D.grid b l).A.grade (F.base c) = F.dim ∧ (D.grid b l).A.cell (F.base c) = c.val :=
  c.property.choose_spec

theorem base_mem (c : F.top) : F.base c ∈ c.val := by
  rw [← (F.base_spec c).2.2]
  exact (D.grid b l).A.inside _

theorem locallyFinite : LocallyFinite (fun c : F.top => c.val) := by
  let f : F.top → Set.range (D.grid b l).A.cell :=
    fun c => ⟨c.val,F.base c,(F.base_spec c).2.2⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun z : Set.range (D.grid b l).A.cell => z.val) eq)
  exact (D.grid b l).A.finite.comp_injective inj

theorem index_move (g : G) (i : F.Index) : ∃ j : F.Index,
    (∀ t, t ∈ i.1.val ↔ g • t ∈ j.1.val) ∧
      MovesGroup g i.2.val.U j.2.val.U ∧ MovesGroup g i.2.val.Q j.2.val.Q := by
  let x := F.base i.1
  obtain ⟨hx,hg,e⟩ := F.base_spec i.1
  have top : (D.grid b l).A.cell (g • x) ∈ F.top :=
    ⟨_,F.live_translate hx g,((D.grid b l).rank g x).trans hg,rfl⟩
  have mem : i.2.val ∈ (D.grid b l).C.offers ((D.grid b l).A.cell x) := by
    unfold x; rw [e]; exact i.2.property
  obtain ⟨B,hB,u,q⟩ := (D.grid b l).moves g x i.2.val mem
  refine ⟨⟨⟨_,top⟩,⟨B,hB⟩⟩,?_,u,q⟩
  intro t
  exact (Set.ext_iff.mp e t).symm.trans ((D.grid b l).cells g x t)

def cut : CutStep π T F.top F.Index b where
  smooth := F.smooth
  K := D.K
  units := F.units
  compact := D.compact
  fixes := D.fixes
  conjugate := D.conj
  anti := D.antitone
  nearby := D.nearby
  across := D.across
  old := F.P
  equiv := F.equiv
  central := F.central
  region c := c.val
  finite := F.locallyFinite
  top i := i.1
  R c := F.P (F.base c)
  constant c x h := F.constant (by rw [(F.base_spec c).2.2];exact h)
  face c x h := fun v => (F.consistent.nest x (F.base c)
    (show x ∈ closure ((D.grid b l).A.cell (F.base c)) by rw [(F.base_spec c).2.2];exact h) v).1
  U i := i.2.val.U
  Q i := i.2.val.Q
  move := F.index_move

def weak : F.cut.Weak := ⟨D.J,D.weak,D.strict,D.left⟩

theorem cut_tops (pos : 0 < F.dim) : F.cut.tops = F.top := by
  ext c
  constructor
  · rintro ⟨i,rfl⟩
    exact i.1.property
  intro hc
  let a : F.top := ⟨c,hc⟩
  have e := F.base_spec a
  obtain ⟨B,hB⟩ := (D.grid b l).cover (F.base a) (pos.trans_eq e.2.1.symm)
  rw [e.2.2] at hB
  exact ⟨⟨a,⟨B,hB⟩⟩,rfl⟩

theorem indexed : F.cut.Indexed (D.grid b l).C := by
  rintro _ ⟨i,rfl⟩ B hB
  exact ⟨⟨i.1,⟨B,hB⟩⟩,rfl,rfl,rfl⟩

attribute [local instance] CutStep.compactK

theorem spread_cut (pos : 0 < F.dim) :
    (D.grid b l).C.Propagates (fun z => F.units z b) F.smooth F.P F.cut.tops := by
  rw [F.cut_tops pos]
  exact F.spreads pos

end CuspidalInduction.Stage
