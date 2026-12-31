import Langlands.Representation.CuspidalInduction.LeviSpace
/-! A nonzero match of translated atoms at just one point determines
the transport of the induced components everywhere else on the flat. -/
noncomputable section
namespace CuspidalInduction.AtPoint
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {K J L H U Q U' Q' : Subgroup G}
    [CompactSpace K] [CompactSpace J] [CompactSpace L] [CompactSpace H]
    (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J)
    (D : AtPoint K L U Q) (E : AtPoint J H U' Q') (smooth : IsSmooth π)
    {g : G} {N : S κ L} {N' : S κ H}

theorem match_levi (sn : N.IsIrreducible) (sn' : N'.IsIrreducible)
    (levi : MovesGroup g L H) (neg : MovesGroup g (Q ⊓ K) (Q' ⊓ J))
    {M : Subrepresentation (π.comp K.subtype)} (simple : IsAtom M)
    (h : M.toSubmodule ≤ D.part hK smooth N) (k : M.toSubmodule ≤ (E.part hJ smooth N').comap (π g)) :
    leviSpace smooth L N ≤ (leviSpace smooth H N').comap (π g) := by
  obtain ⟨w,hw,hq,ne⟩ := (D.occurrence hK smooth N sn M simple h).2
  exact Blocks.common (D.levi_units hK) (X := Factors.restricted L smooth) (Z := Factors.restricted H smooth)
    sn (translateBy π g) (conjugate_action g levi) (D.neg_levi smooth N hK sn (h hw) hq)
      (E.neg_levi smooth N' hJ sn' (k hw) (neg.fixed hq)) ne

theorem ordered_hit (sn : N.IsIrreducible)
    {M : Subrepresentation (π.comp K.subtype)} (simple : IsAtom M)
    (h : M.toSubmodule ≤ D.part hK smooth N)
    (A : OrbitGroup π) (pos : A.H = U ⊓ K) :
    ∃ w ∈ M, w ∈ fixedVectors π (Q ⊓ K) ∧ A.avg w ∈ M ∧ A.avg w ≠ 0 := by
  obtain ⟨f,⟨w,hw,hq,ne⟩⟩ := D.occurrence hK smooth N sn M simple h
  have prod : ∀ k ∈ K, ∃ u ∈ A.H, ∃ l,
      (∀ a, a ∈ A.H ↔ l*a*l⁻¹ ∈ A.H) ∧ ∃ q ∈ Q ⊓ K, u*l*q = k := by
    rw [pos]
    exact D.decompose
  have inject := atom_inject simple A (Q ⊓ K) (by rw [pos];exact f) prod
  have stable : Stable π K M.toSubmodule := fun k hk => M.apply_mem_toSubmodule ⟨k,hk⟩
  exact ⟨w,hw,hq,stable.mean A (show A.H ≤ K by rw [pos];exact inf_le_right) hw,
    fun e => ne (inject _ ⟨hw,hq⟩ e)⟩

theorem transport (sn : N.IsIrreducible) (sn' : N'.IsIrreducible)
    (group : MovesGroup g K J) (pos : MovesGroup g (U ⊓ K) (U' ⊓ J))
    (neg : MovesGroup g (Q ⊓ K) (Q' ⊓ J))
    (levi : leviSpace smooth L N ≤ (leviSpace smooth H N').comap (π g)) :
    D.part hK smooth N ≤ (E.part hJ smooth N').comap (π g) := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule hK _ (Factors.restricted K smooth).isSmooth
  let A := Factors.radical K hK smooth D.D.U
  let B := Factors.radical J hJ smooth E.D.U
  have ha : A.H = U ⊓ K := D.pos
  have hb : B.H = U' ⊓ J := E.pos
  apply atom_test (D.full hK smooth N).sub
  intro M simple h
  obtain ⟨w,hw,hq,hm,ne⟩ := D.ordered_hit hK smooth sn simple h A ha
  have key : B.avg (π g w) ∈ E.part hJ smooth N' :=
    E.lift_levi smooth N' hJ sn' (levi (D.neg_levi smooth N hK sn (h hw) hq)) (neg.fixed hq) B hb
  have eq : MovesGroup g A.H B.H := by rw [ha,hb];exact pos
  rw [A.transport B g eq] at key
  exact (group.inverse_full (E.full hJ smooth N')).contains_of_inter simple hm key ne

end CuspidalInduction.AtPoint
