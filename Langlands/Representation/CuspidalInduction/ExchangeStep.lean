import Langlands.Representation.CuspidalInduction.FlatCover
/-! Realize both sides of a cut in a single propagation language.
The change-of-apartment input now involves only the geometry. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
open scoped NNReal
universe u v a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} (A : CutStep π T X I b)
    {x : T} {U Q : Subgroup G}

abbrev atDepth (s : ℝ≥0) := fun z => A.K z s
local instance cp (s : ℝ≥0) (z : T) : CompactSpace (A.atDepth s z) :=
  isCompact_iff_compactSpace.mp (A.compact z s)

def tops : Set (Set T) := Set.range (fun i => A.region (A.top i))

namespace SmallerFlat
variable {A} {i : A.incident x} (R : A.SmallerFlat s i U Q)

def before : FlatModel (A.atDepth b) :=
  ⟨R.P,R.H,A.U i.val,A.Q i.val,R.compH,R.E⟩

def afterCut : FlatModel (A.atDepth s) :=
  ⟨R.Z,R.J,U,Q,R.compJ,R.F⟩

variable [T2Space G] [TotallyDisconnectedSpace G]

theorem old_transport {C : FlatCover (A.atDepth b)}
    (prop : C.Propagates (fun z => A.units z b) A.smooth A.old A.tops)
    (hc : R.before ∈ C.offers (A.region (A.top i.val))) :
    R.OldTransport := by
  intro N sn y hy hit
  exact C.all_flats (fun z => A.units z b) A.smooth A.old prop A.equiv A.central
    (fun g z => A.conjugate g z b) ⟨i.val,rfl⟩ hc hy N sn hit

theorem new_type (hs : s < b) (old : R.OldTransport)
    (M : Subrepresentation (π.comp (A.K x s).subtype)) (simple : IsAtom M)
    (prior : M.toSubmodule ≤ (A.R (A.top i.val)).range)
    (pure : M.toSubmodule ≤ (A.pair x s i.val).space) :
    R.afterCut.HasType (fun z => A.units z s) A.smooth (A.purified hs) x M := by
  obtain ⟨N,sn,start,all⟩ := R.spread M simple prior pure hs old
  refine ⟨R.point,N,sn,start,?_⟩
  intro z hz
  rw [A.image_new]
  exact all z hz

end SmallerFlat

def Refined (s : ℝ≥0) (C : FlatCover (A.atDepth b)) (D : FlatCover (A.atDepth s))
    (newTop : Set (Set T)) : Prop :=
  ∀ c ∈ newTop, ∀ t ∈ c, ∀ i : A.incident t,
    ∃ U Q : Subgroup G, ∃ R : A.SmallerFlat s i U Q,
      R.before ∈ C.offers (A.region (A.top i.val)) ∧ R.afterCut ∈ D.offers c

def Joined (s : ℝ≥0) (C : FlatCover (A.atDepth b)) (first : T → T → T) : Prop :=
  ∀ t z, t ≠ z → ∀ i : A.incident t, ∀ j : A.incident z,
    (∃ v, A.R (A.top j.val) (A.R (A.top i.val) v) ≠ 0) →
    ∃ D : A.ThroughLine s (first t z) i j, D.left.before ∈ C.offers (A.region (A.top D.k.val))

variable [T2Space G] [TotallyDisconnectedSpace G]
    {C : FlatCover (A.atDepth b)} {D : FlatCover (A.atDepth s)}
    (prop : C.Propagates (fun z => A.units z b) A.smooth A.old A.tops)

include prop in
theorem new_propagation (hs : s < b) {newTop : Set (Set T)}
    (refined : A.Refined s C D newTop) :
    D.Propagates (fun z => A.units z s) A.smooth (A.purified hs) newTop := by
  intro c hc t ht M simple keep
  rw [A.image_new] at keep
  obtain ⟨i,h,p⟩ := A.choose_incident hs M simple keep
  obtain ⟨U,Q,R,hc',hd⟩ := refined c hc t ht i
  exact ⟨R.afterCut,hd,R.new_type hs (R.old_transport prop hc') M simple h p⟩

include prop in
theorem access {first : T → T → T} (lines : A.Joined s C first) :
    A.Accessible s first := by
  intro t z ne i j hit
  obtain ⟨B,h⟩ := lines t z ne i j hit
  exact ⟨B,B.left.old_transport prop h⟩

end CuspidalInduction.CutStep
