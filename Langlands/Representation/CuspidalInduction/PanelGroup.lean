import Langlands.Representation.CuspidalInduction.GroupFlags
import Langlands.Representation.CuspidalInduction.Absorption

/-! Obtain the two-point product and the stabilizer test from the
strict Iwahori product, the Levi generators and open-cell separation. -/
noncomputable section
namespace CuspidalInduction
universe u
variable {G : Type u} [Group G] {U Q L K J H I : Subgroup G}

/-- K is the connected wall group, H the connected group on the
incoming side, J and I the two strict groups, in that order. -/
structure PanelGroup (K H J I L U Q : Subgroup G) : Prop where
  face : H ≤ K
  strict : J ≤ H
  incoming : Q ⊓ K = Q ⊓ J
  outgoing : U ⊓ K = U ⊓ I
  generate : H ≤ (L ⊓ H) ⊔ J
  normalize : ∀ l ∈ L ⊓ H, MovesGroup l J J
  normal : ∀ l ∈ L, MovesGroup l Q Q
  cell : ∀ q ∈ Q, ∀ l ∈ L, q*l ∈ U → q*l = 1
  prod : OrderedOnto J (Q ⊓ J) (L ⊓ J) (U ⊓ J)

namespace PanelGroup
variable (A : PanelGroup K H J I L U Q)
include A

theorem weak : OrderedOnto H (Q ⊓ K) (L ⊓ K) (U ⊓ J) := by
  intro g hg
  obtain ⟨l,hl,j,hj,rfl⟩ := product_of_normalizes A.normalize (A.generate hg)
  obtain ⟨q,hq,a,ha,u,hu,rfl⟩ := A.prod j hj
  have jk := A.strict.trans A.face
  have qk : q ∈ Q ⊓ K := ⟨hq.1,jk hq.2⟩
  exact ⟨_,((A.normal l hl.1).inf (MovesGroup.same (A.face hl.2)) q).mp qk,
    l*a,⟨L.mul_mem hl.1 ha.1,K.mul_mem (A.face hl.2) (jk ha.2)⟩,u,hu,by group⟩

theorem meet : U ⊓ H = U ⊓ J := by
  apply le_antisymm _ (inf_le_inf_left _ A.strict)
  intro m hm
  obtain ⟨q,hq,l,hl,u,hu,eq⟩ := A.weak m hm.2
  have inU := U.mul_mem hm.1 (U.inv_mem hu.1)
  rw [← eq,mul_inv_cancel_right] at inU
  rw [A.cell q hq.1 l hl.1 inU,one_mul] at eq
  exact eq ▸ hu

theorem not_in {m : G} (hm : m ∈ U ⊓ I) (ne : m ∉ U ⊓ J) : m ∉ H :=
  fun h => ne (A.meet ▸ (show m ∈ U ⊓ H from ⟨hm.1,h⟩))

theorem switch {m n : G} (inside : n ∈ K)
    (posNeg : MovesGroup n U Q) (negPos : MovesGroup n Q U) (levi : MovesGroup n L L)
    (dc : ∃ d ∈ H, ∃ e ∈ H, d*n*e = m) : Switch (U ⊓ I) (Q ⊓ J) m := by
  rw [← A.outgoing,← A.incoming]
  exact A.weak.absorb (inf_le_inf_left _ (A.strict.trans A.face))
    (by rw [A.incoming];exact inf_le_right.trans A.strict) A.normal inside posNeg negPos levi dc

end PanelGroup
end CuspidalInduction
