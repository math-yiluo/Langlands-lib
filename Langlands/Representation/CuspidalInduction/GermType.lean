import Langlands.Representation.CuspidalInduction.FlatMove
/-! Type comparison at a common germ, after removing the middle
factor. The common compact subgroup is normalized by both factors. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep CategoryTheory
universe u v
variable {G : Type u} [Group G] {K L H U Q U' Q' : Subgroup G} {g : G}

structure GermProduct (K L U Q : Subgroup G) (g : G) : Prop where
  split : ∃ u ∈ U, ∃ q ∈ Q, MovesGroup u K K ∧ MovesGroup q K K ∧ g = u*q
  positive : ∀ l ∈ L, MovesGroup l U U
  negative : ∀ l ∈ L, MovesGroup l Q Q

namespace GermProduct
variable (c : GermProduct K L U Q g)

include c in
theorem normal : MovesGroup g K K := by
  obtain ⟨u,_,q,_,hu,hq,rfl⟩ := c.split
  exact hu.mul hq

theorem remove_middle {u l v : G} (hu : u ∈ U) (hv : v ∈ Q)
    (nu : MovesGroup u K K) (nl : MovesGroup l K K) (nv : MovesGroup v K K)
    (levi : MovesGroup l Q Q) (eq : g = u*l*v)
    (pos : ∀ a ∈ L, MovesGroup a U U) (neg : ∀ a ∈ L, MovesGroup a Q Q) :
    GermProduct K L U Q (g*l⁻¹) := by
  refine ⟨⟨u,hu,l*v*l⁻¹,(levi v).mp hv,nu,(nl.mul nv).mul nl.inv,?_⟩,pos,neg⟩
  rw [eq,mul_assoc u l v,mul_assoc]

end GermProduct

theorem pull_fixed {W : Type v} [AddCommGroup W] [Module κ W] {ρ : Representation κ G W}
    {M M₀ : Submodule κ W} (tr : M₀ = M.map (ρ g⁻¹)) (move : MovesGroup g Q Q')
    (visible : ∃ w ∈ M, w ∈ fixedVectors ρ Q' ∧ w ≠ 0) :
    ∃ w ∈ M₀, w ∈ fixedVectors ρ Q ∧ w ≠ 0 := by
  obtain ⟨w,hw,f,ne⟩ := visible
  rw [tr]
  exact ⟨ρ g⁻¹ w,⟨w,hw,rfl⟩,move.inv.fixed f,translate_ne ne _⟩

namespace AtPoint
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    [CompactSpace K] [CompactSpace L] [CompactSpace H]
    (hK : InvertibleProOrder κ K)
    (D : AtPoint K L U Q) (E : AtPoint K H U' Q') (smooth : IsSmooth π)
    {N : S κ L} {N' : S κ H} {M : Subrepresentation (π.comp K.subtype)}

theorem germ_label (sn : N.IsIrreducible) (sn' : N'.IsIrreducible)
    (simple : IsAtom M)
    (left : M.toSubmodule ≤ D.part hK smooth N)
    (right : M.toSubmodule ≤ E.part hK smooth N')
    (c : GermProduct K L U Q g)
    (pos : MovesGroup g (U ⊓ K) (U' ⊓ K))
    (neg : MovesGroup g (Q ⊓ K) (Q' ⊓ K)) :
    M.toSubmodule.map (π g⁻¹) ≤ D.part hK smooth N := by
  let a := conjugate_action (π := π) g⁻¹ c.normal.inv
  let M₀ := a.shift M
  have s₀ : IsAtom M₀ := a.atom simple
  have tr : M₀.toSubmodule = M.toSubmodule.map (π g⁻¹) := rfl
  obtain ⟨fu,fq⟩ := E.occurrence hK smooth N' sn' M simple right
  obtain ⟨u,hu,q,hq,nu,nq,eq⟩ := c.split
  have tr' : M₀.toSubmodule = M.toSubmodule.map (π (q⁻¹ * u⁻¹)) := by
    rw [tr,eq,mul_inv_rev]
  rw [← tr,D.swap_part]
  exact D.swap.two_shifts hK smooth sn s₀ simple (by rw [← D.swap_part]; exact left)
    (Q.inv_mem hq) (U.inv_mem hu) nq.inv nu.inv c.negative c.positive tr'
    (pull_fixed tr neg fq) (pull_fixed tr pos fu)

theorem germ_iso (sn : N.IsIrreducible) (sn' : N'.IsIrreducible)
    (simple : IsAtom M)
    (left : M.toSubmodule ≤ D.part hK smooth N)
    (right : M.toSubmodule ≤ E.part hK smooth N')
    (c : GermProduct K L U Q g)
    (pos : MovesGroup g (U ⊓ K) (U' ⊓ K))
    (neg : MovesGroup g (Q ⊓ K) (Q' ⊓ K)) :
    Nonempty ((Factors.restricted K smooth).subrepresentation
      ((conjugate_action (π := π) g⁻¹ c.normal.inv).shift M) ≅
        (Factors.restricted K smooth).subrepresentation M) :=
  D.same_type hK smooth sn simple ((conjugate_action g⁻¹ c.normal.inv).atom simple)
    left (D.germ_label hK E smooth sn sn' simple left right c pos neg)

theorem germ_levi (sn : N.IsIrreducible) (sn' : N'.IsIrreducible)
    (simple : IsAtom M)
    (left : M.toSubmodule ≤ D.part hK smooth N)
    (right : M.toSubmodule ≤ E.part hK smooth N')
    (c : GermProduct K L U Q g)
    (levi : MovesGroup g L H)
    (pos : MovesGroup g (U ⊓ K) (U' ⊓ K))
    (neg : MovesGroup g (Q ⊓ K) (Q' ⊓ K)) :
    leviSpace smooth L N ≤ (leviSpace smooth H N').comap (π g) := by
  refine D.match_levi hK hK E smooth sn sn' levi neg
    ((conjugate_action g⁻¹ c.normal.inv).atom simple)
    (D.germ_label hK E smooth sn sn' simple left right c pos neg) ?_
  rintro _ ⟨v,hv,rfl⟩
  change π g (π g⁻¹ v) ∈ E.part hK smooth N'
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  exact right hv

end AtPoint
end CuspidalInduction
