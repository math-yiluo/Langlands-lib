import Langlands.Representation.CuspidalInduction.LocalCenter.System
import Langlands.Representation.CuspidalInduction.PureSystem.Planes
import Langlands.Representation.CuspidalInduction.Opposite
import Langlands.Representation.CuspidalInduction.FullType

/-! The class test on an old incident cell and its chosen plane. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s : ℝ≥0} {l : List ℝ≥0}

/-- Both opposite fixed spaces are nonzero. Their vectors may differ. -/
def PureAlong {K : Subgroup G} (U Q : Subgroup G) (M : S κ K) : Prop :=
  Occurs M.representation (U.subgroupOf K) ∧ Occurs M.representation (Q.subgroupOf K)

theorem PureAlong.iso {K U Q : Subgroup G} {M N : S κ K} (h : PureAlong U Q M) (i : M ≅ N) :
    PureAlong U Q N :=
  ⟨occurs_of_equiv (equivOfIso i) h.1,occurs_of_equiv (equivOfIso i) h.2⟩

theorem pureAlong_iff [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (uK : D.InvertibleLevels κ) (F : Model D s) {x : T} (hx : x ∈ F.pts)
    {M : S κ (D.K x s)} (sm : M.IsIrreducible) :
    PureAlong F.U F.Q M ↔ ∃ N : S κ F.L, N.IsIrreducible ∧
      Nonempty (inducedAt (fun z => uK z s) F x hx N ≅ M) := by
  let A := F.atPt x hx
  have mapinj := Subgroup.map_injective (f := (D.K x s).subtype) (Subgroup.subtype_injective _)
  have pos : A.D.U = F.U.subgroupOf (D.K x s) :=
    mapinj (A.pos.trans (F.U.subgroupOf_map_subtype _).symm)
  have neg : A.D.V = F.Q.subgroupOf (D.K x s) :=
    mapinj (A.neg.trans (F.Q.subgroupOf_map_subtype _).symm)
  unfold PureAlong
  rw [← pos,← neg,← res_iff A.D (uK x s) A.product M sm]
  exact pure_iff_label (fun z => uK z s) F hx sm

namespace System
variable (e : System D κ b l) (hs : s < b) (n : ℕ)

/-- The old stalk tested at a point of its closure at depth `s`. -/
def incidentSel {x y : T} (i : (D.grid b l).A.face x y) (hs : s < b) : Sel κ (D.K x s) :=
  (e.atPoint y).up (fixed_in_cell D hs i).choose_spec.2.1

/-- One old cell witnesses both survival and purity. -/
def pureAt (hs : s < b) (n : ℕ) (x : T) : Sel κ (D.K x s) where
  keep M := ∃ y, (D.grid b l).A.grade y = n ∧ ∃ i : (D.grid b l).A.face x y,
    (e.incidentSel i hs).keep M ∧ ∃ F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y),
      PureAlong F.U F.Q M
  simple := by
    rintro _ ⟨_,_,i,h,_⟩
    exact (e.incidentSel i hs).simple h
  iso := by
    rintro _ _ a ⟨y,hy,i,k,F,hF,p⟩
    exact ⟨y,hy,i,(e.incidentSel i hs).iso a k,F,hF,p.iso a⟩

theorem keep_pureAt_iff (x : T) (M : S κ (D.K x s)) :
    (e.pureAt hs n x).keep M ↔ M.IsIrreducible ∧
      ∃ y, (D.grid b l).A.grade y = n ∧ (D.grid b l).A.face x y ∧
      ∃ le : D.K y b ≤ D.K x s, (∃ Y, (e.atPoint y).keep Y ∧ Appears Y (restr le M)) ∧
        ∃ F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y), PureAlong F.U F.Q M := by
  constructor
  · rintro ⟨y,h,i,⟨sm,hit⟩,p⟩
    exact ⟨sm,y,h,i,(fixed_in_cell D hs i).choose_spec.2.1,hit,p⟩
  rintro ⟨sm,y,h,i,_,hit,p⟩
  exact ⟨y,h,i,⟨sm,hit⟩,p⟩

/-- Union of closures of the old cells of grade `n` meeting classwise support. -/
def oldStar (n : ℕ) : Set T :=
  {x | ∃ y ∈ e.support, (D.grid b l).A.grade y = n ∧ (D.grid b l).A.face x y}

theorem support_pureAt_le : {x | ∃ M, (e.pureAt hs n x).keep M} ⊆ e.oldStar n := by
  rintro x ⟨M,h⟩
  obtain ⟨_,y,g,i,_,⟨Y,k,_⟩,_⟩ := (e.keep_pureAt_iff hs n x M).mp h
  exact ⟨y,⟨Y,k⟩,g,i⟩

end System
end CuspidalInduction.LocalCenter
