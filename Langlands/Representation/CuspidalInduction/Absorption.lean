import Langlands.Representation.CuspidalInduction.ProductFactors
import Langlands.Representation.CuspidalInduction.Normal

/-! Opposite absorption only uses one ordered factorization of the
two-point subgroup. Inverting that factorization supplies the other.
All intersections remain subgroups of the original ambient group. -/
noncomputable section
namespace CuspidalInduction
universe u
variable {G : Type u} [Group G] {U Q L K J H I : Subgroup G} {g m n : G}

theorem Switch.transfer {U' Q' : Subgroup G} (t : Switch U Q m)
    (u : MovesGroup g U U') (q : MovesGroup g Q Q') :
    Switch U' Q' (g*m*g⁻¹) := by
  obtain ⟨a,ha,b,c,hc,rfl,swap⟩ := t
  refine ⟨_,(q a).mp ha,g*b*g⁻¹,_,(q c).mp hc,by group,?_⟩
  exact (q.mul (show MovesGroup b U Q from swap)).mul u.inv

def OrderedOnto (H Q L U : Subgroup G) : Prop :=
  ∀ h ∈ H, ∃ q ∈ Q, ∃ l ∈ L, ∃ u ∈ U, q*l*u = h

theorem OrderedOnto.reverse (a : OrderedOnto H Q L U) : OrderedOnto H U L Q := by
  intro h hh
  obtain ⟨q,hq,l,hl,u,hu,eq⟩ := a h⁻¹ (H.inv_mem hh)
  exact ⟨_,U.inv_mem hu,_,L.inv_mem hl,_,Q.inv_mem hq,by
    rw [mul_assoc,← mul_inv_rev,← mul_inv_rev,eq,inv_inv]⟩

theorem AtPoint.onto [TopologicalSpace G] (A : AtPoint J L U Q) :
    OrderedOnto J (U ⊓ J) L (Q ⊓ J) := by
  intro h hh
  obtain ⟨⟨u,l,q⟩,eq⟩ := A.product.2.2.2 ⟨h,hh⟩
  refine ⟨u.val.val,?_,l.val,l.property,q.val.val,?_,congrArg Subtype.val eq⟩
  · rw [← A.pos]
    exact ⟨u.val,u.property,rfl⟩
  rw [← A.neg]
  exact ⟨q.val,q.property,rfl⟩

theorem OrderedOnto.absorb (a : OrderedOnto H (Q ⊓ K) (L ⊓ K) (U ⊓ J))
    (pos : U ⊓ J ≤ U ⊓ K) (neg : Q ⊓ K ≤ H)
    (normal : ∀ l ∈ L, MovesGroup l Q Q) (inside : n ∈ K)
    (posNeg : MovesGroup n U Q) (negPos : MovesGroup n Q U) (levi : MovesGroup n L L)
    (dc : ∃ d ∈ H, ∃ e ∈ H, d*n*e = m) : Switch (U ⊓ K) (Q ⊓ K) m := by
  have stable := MovesGroup.same inside
  have swap := posNeg.inf stable
  apply double_coset_switch a a.reverse _ _ _ _ swap dc
  · intro p hp
    apply neg
    simpa using (((negPos.inf stable).inv p).mp (pos hp))
  · exact fun p hp => (swap p).mp (pos hp)
  · exact fun l hl => ((levi.inf stable) l).mp hl
  exact fun l hl => (normal _ hl.1).inf (MovesGroup.same hl.2)

end CuspidalInduction
