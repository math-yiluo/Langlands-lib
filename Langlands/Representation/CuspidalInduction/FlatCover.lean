import Langlands.Representation.CuspidalInduction.FlatExchange
/-! The existential version of propagation implies its all-apartments
version. The compatibility required of charts is independent of the
representation. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type v} [MulAction G T] {K : T → Subgroup G}

/-- Several flats may model the same open cell. -/
structure FlatCover (K : T → Subgroup G) where
  offers : Set T → Set (FlatModel K)
  contains : ∀ c, ∀ F ∈ offers c, c ⊆ F.pts
  align : ∀ c, ∀ F ∈ offers c, ∀ B ∈ offers c, ∀ x ∈ c, Nonempty (F.Reach B x)

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]

theorem intersect_atom {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K : Subgroup G} [CompactSpace K]
    (hK : InvertibleProOrder κ K) (smooth : IsSmooth π) {A B : Submodule κ V}
    (a : Full (π.comp K.subtype) A) (b : Full (π.comp K.subtype) B)
    (hit : ∃ v ∈ A, v ∈ B ∧ v ≠ 0) :
    ∃ M : Subrepresentation (π.comp K.subtype), IsAtom M ∧ M.toSubmodule ≤ A ∧ M.toSubmodule ≤ B := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule hK _ (Factors.restricted K smooth).isSmooth
  obtain ⟨v,hv,hw,ne⟩ := hit
  have nz : ¬ (a.inf b).sub.toSubmodule ≤ ⊥ :=
    fun le => ne ((Submodule.mem_bot κ).mp (le (show v ∈ A ⊓ B from ⟨hv,hw⟩)))
  obtain ⟨M,hm,le,_⟩ := atom_witness (a.inf b).sub ⊥ nz
  exact ⟨M,hm,fun _ hx => (le hx).1,fun _ hx => (le hx).2⟩

namespace FlatCover
variable [∀ x, CompactSpace (K x)] {V : Type (max u uk)} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} (F : FlatCover K) (units : ∀ z, InvertibleProOrder κ (K z)) (smooth : IsSmooth π)
    (P : T → Module.End κ V)

def Propagates (top : Set (Set T)) : Prop :=
  ∀ c ∈ top, ∀ x ∈ c, ∀ M : Subrepresentation (π.comp (K x).subtype), IsAtom M →
    M.toSubmodule ≤ (P x).range → ∃ A ∈ F.offers c, A.HasType units smooth P x M

theorem all_flats {top : Set (Set T)} (prop : F.Propagates units smooth P top)
    (equiv : Equivariant π P) (central : ∀ x, Central (π.comp (K x).subtype) (P x))
    (move : ∀ g : G, ∀ z, MovesGroup g (K z) (K (g • z)))
    {c : Set T} (hc : c ∈ top) {A : FlatModel K} (ha : A ∈ F.offers c)
    {x : T} (hx : x ∈ c) (N : S κ A.L) (sn : N.IsIrreducible)
    (hit : ∃ v ∈ (A.atPt x (F.contains c A ha hx)).part (units _) smooth N, v ∈ (P x).range ∧ v ≠ 0) :
    A.Spread units smooth P N := by
  obtain ⟨M,hm,hM,pM⟩ := intersect_atom (units x) smooth
    ((A.atPt x (F.contains c A ha hx)).full (units _) smooth N) (central x).full hit
  obtain ⟨B,hb,ty⟩ := prop c hc x hx M hm pM
  obtain ⟨r⟩ := F.align c A ha B hb x hx
  exact A.exchange B units smooth P equiv move r (F.contains c A ha hx) M hm N sn hM ty

end FlatCover
end CuspidalInduction
