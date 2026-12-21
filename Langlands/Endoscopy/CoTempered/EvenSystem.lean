import Langlands.Endoscopy.Classical.EvenFullCuts
import Langlands.Endoscopy.CoTempered.ComponentChart

/-! # The standard full even orthogonal system and its special orthogonal component -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even
open CoTempered
open EvenOrthogonal (Cuts StandardFlag FullCut)
open scoped Langlands.PadicField.CanonicalLocalField PadicFull

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

namespace FullSystem

/-- A single block acts on the GL coordinates indexed by its unique endpoint. -/
def block (F : PadicField.{u} p) (c : Cuts m) (k : ℕ) (he : c.ends = {k}) :
    c.Blocks F.Carrier ≃ₜ* GeneralLinear k F.Carrier := by
  let b : c.ends := ⟨k, by simp [he]⟩
  letI : Unique c.ends := ⟨⟨b⟩, fun x => Subtype.ext (by
    have hx := x.property
    simpa [he,b] using hx)⟩
  have hw : c.width b = k := by simp [Cuts.width, Cuts.start, he, b, Finset.filter_singleton]
  let e : c.Blocks F.Carrier ≃ₜ* GeneralLinear (c.width b) F.Carrier :=
    ContinuousMulEquiv.mk' (Homeomorph.piUnique (fun i : c.ends =>
      GeneralLinear (c.width i) F.Carrier)) (fun _ _ => rfl)
  exact hw ▸ e

private def withResidual {X Y Z : Type u} [Group X] [Group Y] [Group Z]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (e : X ≃ₜ* Y) :
    X × Z ≃ₜ* Y × Z :=
  ContinuousMulEquiv.mk' (e.toHomeomorph.prodCongr (Homeomorph.refl Z))
    (fun x y => Prod.ext (map_mul e x.1 y.1) rfl)

private def withTrivial (X : Type u) [Group X] [TopologicalSpace X] :
    X ≃ₜ* X × PUnit.{u+1} :=
  ContinuousMulEquiv.mk' (Homeomorph.prodPUnit X).symm (fun _ _ => rfl)

/-- Product coordinates detecting the special subgroup in the residual factor. -/
structure Coordinates (s : StandardFlag m d) (k : ℕ) where
  H : Type u
  [grp : Group H]
  [top : TopologicalSpace H]
  K : Subgroup H
  equiv : fullM s ≃ₜ* GeneralLinear k F.Carrier × H
  mem : ∀ g : fullM s, g.val ∈ special m d ↔ (equiv g).2 ∈ K

attribute [instance] Coordinates.grp Coordinates.top

theorem terminal_inside (r : {r : F.Carrier // r ^ 2 = d.val}) (hm : 0 < m) :
    fullP (FullCut.std (d := d) (.terminal r hm)) ≤ special m d :=
  fullP_le_special_full _ (by simp [FullCut.std])
    (by simp [FullCut.std,FullCut.empty,Cuts.last,hm.ne])

/-- The smaller orthogonal factor for common cuts, and a trivial factor at either wing. -/
def coordinates (i : FullCut m d) : Coordinates i.std i.size := by
  cases i with
  | common k hp hk =>
    let s := FullCut.std (d := d) (.common k hp hk)
    let a := FullLevi.stableProduct s (.inl rfl)
    let e := block F s.cuts k rfl
    refine ⟨fullPoints (m - s.cuts.last) d, special _ d,
      a.equiv.symm.trans (withResidual e), ?_⟩
    intro g
    change g.val ∈ special m d ↔ (a.equiv.symm g).2 ∈ special _ d
    obtain ⟨⟨x,h⟩,rfl⟩ := a.equiv.surjective g
    rw [a.equiv.symm_apply_apply]
    exact a.component x h
  | terminal r hm =>
    let c := FullCut.empty m
    let a := FullLevi.wingProduct (d := d) c r (by simpa [c, FullCut.empty, Cuts.last] using hm)
    let e := block F c.finish (m+1) (by simp [c,Cuts.finish,FullCut.empty])
    refine ⟨PUnit.{u+1}, ⊤, a.equiv.symm.trans (e.trans (withTrivial _)), ?_⟩
    intro g
    exact iff_of_true (terminal_inside r hm ((fullParabolicStatement F m d _).1.levi_le
      g.property)) (Subgroup.mem_top _)

/-- The explicit Levi and unipotent radical at one nonzero cut. -/
def levi (i : FullCut m d) : ClassicalLevi F.Carrier (fullP i.std) where
  M := fullM i.std
  U := fullN i.std
  decomp := (fullParabolicStatement F m d i.std).1
  closed := (fullParabolicStatement F m d i.std).2
  k := i.size
  pos := i.size_pos
  H := (coordinates i).H
  equiv := (coordinates i).equiv

def component (i : FullCut m d) : (levi i).Component (special m d) where
  radical := fullN_le_special i.std
  K := (coordinates i).K
  mem := (coordinates i).mem

/-- The same involution works in all common Levis. -/
def index (m : ℕ) (d : F.Carrierˣ) : Aubert.Twisted.IndexTwo (special m d) := by
  let h := (exists_reflection_full (F := F) (m := m) (d := d)).choose_spec.1
  exact ⟨_,h.outside,h.sq,fun x => or_iff_not_imp_left.mpr (h.right_coset x)⟩

theorem index_common {k : ℕ} (hp : 0 < k) (hk : k ≤ m) :
    (index m d).ε ∈ fullM (FullCut.std (d := d) (.common k hp hk)) :=
  (exists_reflection_full (F := F) (m := m) (d := d)).choose_spec.2 _ (.inl rfl)

theorem reflection (m : ℕ) (d : F.Carrierˣ) :
    GenericIntertwining.Component.Reflection (special m d) (index m d).ε :=
  (exists_reflection_full (F := F) (m := m) (d := d)).choose_spec.1

theorem common_outside {k : ℕ} (hp : 0 < k) (hk : k ≤ m) :
    ¬ fullP (FullCut.std (d := d) (.common k hp hk)) ≤ special m d :=
  fun h => (index m d).not_mem (h ((fullParabolicStatement F m d _).1.levi_le
    (index_common hp hk)))

/-- Collect a Levi together with its component comparison for transport in `P`. -/
structure Entry (P : Subgroup (fullPoints m d)) where
  L : ClassicalLevi F.Carrier P
  C : L.Component (special m d)
  closed : IsClosed (L.M : Set (fullPoints m d))

def atCut (i : FullCut m d) : Entry (fullP i.std) :=
  ⟨levi i, component i, isClosed_fullM i.std⟩

abbrev Max (P : Subgroup (fullPoints m d)) :=
  Maximal (fun Q => Q ∈ Set.range (fullP (m := m) (d := d)) ∧ Q ≠ ⊤) P

private def selectEntry {I X : Type*} (f : I → X) (B : X → Type*) (a : ∀ i, B (f i))
    (x : X) (h : ∃! i, f i = x) : B x :=
  h.exists.choose_spec ▸ a h.exists.choose

private theorem selectEntry_apply {I X : Type*} (f : I → X) (B : X → Type*)
    (a : ∀ i, B (f i)) (i : I) (h : ∃! j, f j = f i) :
    selectEntry f B a (f i) h = a i := by
  have aux (j : I) (e : f j = f i) : (e ▸ a j : B (f i)) = a i := by
    obtain rfl := h.unique e rfl
    rfl
  exact aux _ h.exists.choose_spec

def entry (P : Subgroup (fullPoints m d)) (h : Max P) : Entry P :=
  selectEntry (fun i : FullCut m d => fullP i.std) Entry atCut P ((maximal_fullP_iff P).mp h)

theorem entry_cut (i : FullCut m d) : entry (fullP i.std) (maximal_cut i) = atCut i :=
  selectEntry_apply (fun j : FullCut m d => fullP j.std) Entry atCut i
    ((maximal_fullP_iff _).mp (maximal_cut i))

/-- The family of standard full parabolics with explicit product Levi coordinates. -/
def standard (m : ℕ) (d : F.Carrierˣ) : ClassicalParabolics F.Carrier (fullPoints m d) where
  parabolic := Set.range fullP
  levi P h := (entry P h).L

/-- At each maximal proper parabolic the component has the same radical and GL factor. -/
def system (m : ℕ) (d : F.Carrierˣ) : (standard m d).ComponentSystem (special m d) where
  index := index m d
  opened := isOpen_special F m d
  component P h := (entry P h).C
  closed P h := (entry P h).closed

end FullSystem
end Langlands.Endoscopy.ClassicalTits.Even
