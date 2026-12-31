import Langlands.Representation.CuspidalInduction.SupportRank
/-! Starting the next cut by propagation at the old cutoff. At that
cutoff the incident old summands need not be central on every boundary
group. Only a point in the open top cell is used. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact
open scoped NNReal
universe u v a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b : ℝ≥0} (A : CutStep π T X I b)

local instance compactK (s : ℝ≥0) (z : T) : CompactSpace (A.atDepth s z) :=
  isCompact_iff_compactSpace.mp (A.compact z s)

def Indexed (C : FlatCover (A.atDepth b)) : Prop :=
  ∀ c ∈ A.tops, ∀ F ∈ C.offers c, ∃ i, A.region (A.top i) = c ∧ A.U i = F.U ∧ A.Q i = F.Q

variable [T2Space G] [TotallyDisconnectedSpace G]

theorem initial_hit {C : FlatCover (A.atDepth b)}
    (prop : C.Propagates (fun z => A.units z b) A.smooth A.old A.tops) (index : A.Indexed C)
    {c : Set T} (hc : c ∈ A.tops) {x : T} (hx : x ∈ c) (nz : A.old x ≠ 0) :
    x ∈ A.active b := by
  let _ : CompactSpace (A.K x b) := isCompact_iff_compactSpace.mp (A.compact _ _)
  let _ : IsSemisimpleModule (MonoidAlgebra κ (A.K x b))
      (_root_.Representation.asModule (π.comp (A.K x b).subtype)) :=
    SmoothMaschke.isSemisimpleModule (A.units x b) _ (Factors.restricted _ A.smooth).isSmooth
  have h : ∃ v, A.old x v ≠ 0 := by
    by_contra! he; exact nz (LinearMap.ext he)
  obtain ⟨v,hv⟩ := h
  obtain ⟨M,sm,le,_⟩ := (A.central x).full.detect (A.units x b) A.smooth
    (show A.old x v ∈ (A.old x).range from ⟨v,rfl⟩) hv
  obtain ⟨F,off,hf,N,sn,part,_⟩ := prop c hc x hx M sm le
  obtain ⟨i,e,u,q⟩ := index c hc F off
  have hxi : x ∈ A.region (A.top i) := by rwa [e]
  have hit : M.toSubmodule ≤ (A.pair x b i).space := by
    let _ := F.compact
    exact part.trans ((F.atPt x hf).pure (A.units x b) A.smooth N sn (A.pair x b i) rfl
      (congrArg (fun J => J ⊓ A.K x b) u) (congrArg (fun J => J ⊓ A.K x b) q))
  obtain ⟨w,hw,hn⟩ := ((A.pair x b i).pure_test (K := A.K x b) rfl M sm).mp hit
  exact (A.test x b).mpr ⟨⟨i,subset_closure hxi⟩,w,
    (A.constant _ _ hxi) ▸ le hw,hn⟩

end CuspidalInduction.CutStep
