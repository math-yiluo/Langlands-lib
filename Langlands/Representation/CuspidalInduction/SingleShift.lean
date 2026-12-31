import Langlands.Representation.CuspidalInduction.ReversePair
/-! Moving a type along one radical. For the target irreducible it
suffices to have one nonzero vector fixed by the opposite radical. -/
noncomputable section
namespace CuspidalInduction.AtPoint
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {K L U Q : Subgroup G} [CompactSpace K] [CompactSpace L]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (hK : InvertibleProOrder κ K)
    (D : AtPoint K L U Q) (smooth : IsSmooth π)
    {M R : Subrepresentation (π.comp K.subtype)}
    {N : S κ L} {m : G}

theorem shift_along (sn : N.IsIrreducible) (sm : IsAtom M) (sr : IsAtom R)
    (sub : M.toSubmodule ≤ D.part hK smooth N)
    (mem : m ∈ Q) (norm : ∀ k, k ∈ K ↔ m*k*m⁻¹ ∈ K)
    (levi : ∀ l ∈ L, ∀ r, r ∈ Q ↔ l*r*l⁻¹ ∈ Q)
    (tr : R.toSubmodule = M.toSubmodule.map (π m))
    (fixed : ∃ w ∈ R, w ∈ fixedVectors π (U ⊓ K) ∧ w ≠ 0) :
    R.toSubmodule ≤ D.part hK smooth N := by
  let A := Factors.radical K hK smooth D.D.U
  have pos : A.H = U ⊓ K := D.pos
  obtain ⟨⟨w,hw,hq,ne⟩,move⟩ := D.first_average hK hK D smooth N sn M sm sub mem norm levi
    le_rfl tr _ le_rfl A pos
  have prod : ∀ k ∈ K, ∃ u ∈ A.H, ∃ l,
      (∀ a, a ∈ A.H ↔ l*a*l⁻¹ ∈ A.H) ∧ ∃ q ∈ Q ⊓ K, u*l*q = k := by
    rw [pos]
    exact D.decompose
  have inject := atom_inject sr A (Q ⊓ K) (by rw [pos];exact fixed) prod
  have nz : A.avg w ≠ 0 := fun h => ne (inject w ⟨hw,hq⟩ h)
  have stable : Stable π K R.toSubmodule := fun k hk => R.apply_mem_toSubmodule ⟨k,hk⟩
  have hit := stable.mean A (show A.H ≤ K by rw [pos];exact inf_le_right) hw
  exact (D.full hK smooth N).contains_of_inter sr hit (move w hw hq) nz

theorem shift_forward (sn : N.IsIrreducible) (sm : IsAtom M) (sr : IsAtom R)
    (sub : M.toSubmodule ≤ D.part hK smooth N)
    (mem : m ∈ U) (norm : ∀ k, k ∈ K ↔ m*k*m⁻¹ ∈ K)
    (levi : ∀ l ∈ L, ∀ r, r ∈ U ↔ l*r*l⁻¹ ∈ U)
    (tr : R.toSubmodule = M.toSubmodule.map (π m))
    (fixed : ∃ w ∈ R, w ∈ fixedVectors π (Q ⊓ K) ∧ w ≠ 0) :
    R.toSubmodule ≤ D.part hK smooth N := by
  rw [D.swap_part] at sub ⊢
  exact D.swap.shift_along hK smooth sn sm sr sub mem norm levi tr fixed

end CuspidalInduction.AtPoint
