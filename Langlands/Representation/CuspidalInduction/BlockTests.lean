import Langlands.Representation.CuspidalInduction.InitialSpread
/-! Atomwise fixed-vector and injectivity tests on an unbounded direct
sum. Detect a given nonzero vector by one retraction before averaging. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {K : Subgroup G} [CompactSpace K]
    (hK : InvertibleProOrder κ K) {W : Type v} [AddCommGroup W] [Module κ W] {ρ : Representation κ G W}

include hK in
theorem Full.detect {Y : Submodule κ W} (h : Full (ρ.comp K.subtype) Y) (smooth : IsSmooth ρ)
    {w : W} (hw : w ∈ Y) (ne : w ≠ 0) :
    ∃ M : Subrepresentation (ρ.comp K.subtype), IsAtom M ∧ M.toSubmodule ≤ Y ∧
      ∃ f : Module.End κ W, (∀ k ∈ K, ∀ v, f (ρ k v) = ρ k (f v)) ∧
        (∀ v, f v ∈ M) ∧ f w ≠ 0 := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (ρ.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule hK _ (Factors.restricted K smooth).isSmooth
  obtain ⟨M,hm,hM,f,hf,into,hne⟩ := atom_projection h.sub hw ne
  exact ⟨M,hm,hM,f,fun k hk => hf ⟨k,hk⟩,into,hne⟩

namespace AtPoint
variable {L U Q : Subgroup G} [CompactSpace L]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (D : AtPoint K L U Q) (smooth : IsSmooth π)
    {N : S κ L} (sn : N.IsIrreducible)

include sn in
theorem seen (A : OrbitGroup π) (ha : A.H = U ⊓ K) :
    SeenBy π K (D.part hK smooth N) A.avg := by
  intro w hw kill
  by_contra hn
  obtain ⟨M,hm,hM,f,hf,into,ne⟩ := (D.full hK smooth N).detect hK smooth hw hn
  obtain ⟨v,hv,fu,nz⟩ := (D.occurrence hK smooth N sn M hm hM).1
  have hit : ∃ v ∈ M, A.avg v ≠ 0 :=
    ⟨v,hv,by rw [A.id (by rwa [ha])];exact nz⟩
  apply ne
  apply atom_visible hm hit _ (into w)
  have le : A.H ≤ K := by rw [ha];exact inf_le_right
  intro g hg
  rw [← hf g hg,← A.commutes f (fun k hk => hf k (le hk)),kill _ hg,map_zero]

include sn in
theorem faith (A : OrbitGroup π) (ha : A.H = U ⊓ K) :
    FaithfulOn A.avg (D.part hK smooth N ⊓ fixedVectors π (Q ⊓ K)) := by
  intro w hw kill
  by_contra hn
  obtain ⟨M,hm,hM,f,hf,into,ne⟩ := (D.full hK smooth N).detect hK smooth hw.1 hn
  have fixed := (D.occurrence hK smooth N sn M hm hM).1
  have prod : ∀ k ∈ K, ∃ u ∈ A.H, ∃ l,
      (∀ a, a ∈ A.H ↔ l*a*l⁻¹ ∈ A.H) ∧ ∃ q ∈ Q ⊓ K, u*l*q = k := by
    rw [ha]
    exact D.decompose
  apply ne
  apply atom_inject hm A (Q ⊓ K) (by rw [ha];exact fixed) prod
  · refine ⟨into _,?_⟩
    intro q
    change π q.val (f w) = _
    exact (hf _ q.property.2 w).symm.trans (congrArg f (hw.2 q))
  have le : A.H ≤ K := by rw [ha];exact inf_le_right
  rw [← A.commutes f (fun k hk => hf k (le hk)),kill,map_zero]

include sn in
theorem fixed_exists (nonzero : D.part hK smooth N ≠ ⊥) :
    ∃ w ∈ D.part hK smooth N, w ∈ fixedVectors π (U ⊓ K) ∧ w ≠ 0 := by
  obtain ⟨v,hv,nz⟩ := (Submodule.ne_bot_iff _).mp nonzero
  obtain ⟨M,hm,le,_⟩ := (D.full hK smooth N).detect hK smooth hv nz
  obtain ⟨w,hw,f,ne⟩ := (D.occurrence hK smooth N sn M hm le).1
  exact ⟨w,le hw,f,ne⟩

end AtPoint
end CuspidalInduction
