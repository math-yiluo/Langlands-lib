import Langlands.Representation.CuspidalInduction.OrderedFactors
import Langlands.Representation.CuspidalInduction.GroupFlags
import Langlands.Representation.CuspidalInduction.GermType
import Langlands.Representation.CuspidalInduction.RootMotion

/-! Transport actual intersection products, normalizers, and the
four factor conditions through one fixed conjugation. -/
noncomputable section
namespace CuspidalInduction
open Langlands Langlands.Parahoric Langlands.BruhatTits.SpecialCompact
universe u
variable {G : Type u} [Group G] {g : G} {K J L H M N U Q A B V W S R : Subgroup G}
section
variable {G : Type u} [Group G] [TopologicalSpace G] {K M U Q : Subgroup G}

def from_closed_product (prod : HasIwahoriIntersectionDecomposition K M Q U)
    (hu : ∀ m ∈ M, MovesGroup m U U) (hq : ∀ m ∈ M, MovesGroup m Q Q)
    (cu : IsClosed (U : Set G)) (cq : IsClosed (Q : Set G)) :
    AtPoint K (M ⊓ K) U Q := by
  rw [inf_comm M K]
  exact ⟨inf_le_left,⟨U.subgroupOf K,Q.subgroupOf K,continuous_subtype_val.subtype_mk _,
    OrderedFactors.normalizes hu,OrderedFactors.normalizes hq⟩,
    ⟨cu.preimage continuous_subtype_val,cq.preimage continuous_subtype_val,OrderedFactors.multiply prod⟩,
    U.subgroupOf_map_subtype K,Q.subgroupOf_map_subtype K⟩

end

namespace MovesGroup

def equiv (a : MovesGroup g K J) : K ≃ J where
  toFun x := ⟨_,(a x.val).mp x.property⟩
  invFun y := ⟨_,(a.inv y.val).mp y.property⟩
  left_inv x := Subtype.ext (by simp [mul_assoc])
  right_inv y := Subtype.ext (by simp [mul_assoc])

theorem unique_target (a : MovesGroup g K J) (b : MovesGroup g K H) : J = H :=
  a.eq_map.symm.trans b.eq_map

theorem mono (a : MovesGroup g K J) (b : MovesGroup g L H) (sub : K ≤ L) : J ≤ H := by
  rw [← a.eq_map,← b.eq_map]
  exact Subgroup.map_mono sub

theorem product (k : MovesGroup g K J) (m : MovesGroup g M N)
    (q : MovesGroup g Q B) (u : MovesGroup g U A)
    (p : HasIwahoriIntersectionDecomposition K M Q U) :
    HasIwahoriIntersectionDecomposition J N B A := by
  let e := (k.inf u).equiv.prodCongr ((k.inf m).equiv.prodCongr (k.inf q).equiv)
  have eq : orderedIntersectionProduct J N B A ∘ e =
      k.equiv ∘ orderedIntersectionProduct K M Q U := by
    funext a
    apply Subtype.ext
    change g * a.1.val * g⁻¹ * (g * a.2.1.val * g⁻¹) * (g * a.2.2.val * g⁻¹) =
      g * (a.1.val * a.2.1.val * a.2.2.val) * g⁻¹
    group
  have bij : Function.Bijective (orderedIntersectionProduct J N B A ∘ e) := by
    rw [eq]
    exact k.equiv.bijective.comp p
  have b := bij.comp e.symm.bijective
  simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at b
  exact b

theorem normalizes (a : MovesGroup g M N) (u : MovesGroup g U A)
    (norm : ∀ m ∈ M, MovesGroup m U U) : ∀ n ∈ N, MovesGroup n A A := by
  intro n hn
  have k := (u.mul (norm _ ((a.inv n).mp hn))).mul u.inv
  rwa [inv_inv, show g * (g⁻¹*n*g) * g⁻¹ = n by group] at k

theorem factors (k : MovesGroup g K J) (u : MovesGroup g U A) (q : MovesGroup g Q B)
    (p : Pair.Factors K U Q) : Pair.Factors J A B := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (show y ∈ K.map (MulAut.conj g).toMonoidHom from k.eq_map.symm ▸ hy)
  obtain ⟨a,ha,b,hb,rfl⟩ := p x hx
  exact ⟨_,((k.inf u) a).mp ha,_,((k.inf q) b).mp hb,(map_mul (MulAut.conj g) a b).symm⟩

theorem compat (u : MovesGroup g U A) (q : MovesGroup g Q B)
    (v : MovesGroup g V W) (s : MovesGroup g S R)
    (p : CompatibleGroups U Q V S) : CompatibleGroups A B W R :=
  ⟨u.factors v s p.1,q.factors v s p.2.1,v.factors u q p.2.2.1,s.factors u q p.2.2.2⟩

theorem germ (k : MovesGroup g K J) (l : MovesGroup g L H)
    (u : MovesGroup g U A) (q : MovesGroup g Q B) {t : G}
    (p : GermProduct K L U Q t) : GermProduct J H A B (g*t*g⁻¹) := by
  obtain ⟨a,ha,b,hb,na,nb,rfl⟩ := p.split
  refine ⟨⟨_,(u _).mp ha,_,(q _).mp hb,(k.mul na).mul k.inv,(k.mul nb).mul k.inv,?_⟩,
    l.normalizes u p.positive,l.normalizes q p.negative⟩
  group

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem closed (a : MovesGroup g K J) (c : IsClosed (K : Set G)) : IsClosed (J : Set G) := by
  rw [← a.eq_map]
  exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isClosedMap _ c

theorem compact (a : MovesGroup g K J) (c : IsCompact (K : Set G)) : IsCompact (J : Set G) := by
  rw [← a.eq_map]
  exact c.image ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).continuous

def point (k : MovesGroup g K J) (m : MovesGroup g M N) (l : MovesGroup g (M ⊓ K) H)
    (u : MovesGroup g U A) (q : MovesGroup g Q B)
    (p : HasIwahoriIntersectionDecomposition K M Q U)
    (nu : ∀ a ∈ M, MovesGroup a U U) (nq : ∀ a ∈ M, MovesGroup a Q Q)
    (cu : IsClosed (U : Set G)) (cq : IsClosed (Q : Set G)) : AtPoint J H A B := by
  rw [l.unique_target (m.inf k)]
  exact from_closed_product (k.product m q u p) (m.normalizes u nu) (m.normalizes q nq)
    (u.closed cu) (q.closed cq)

end MovesGroup
end CuspidalInduction
