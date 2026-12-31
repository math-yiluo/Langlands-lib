import Langlands.Representation.CuspidalInduction.JacquetRay
import Langlands.Representation.CuspidalInduction.Detection
import Langlands.Representation.CuspidalInduction.PurePart
/-! Normal crossing. The support input concerns products of stalk
projections, and the opposition input concerns the group alone. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}

def FaithfulOn (T : Module.End κ V) (W : Submodule κ V) : Prop :=
  ∀ v ∈ W, T v = 0 → v = 0

theorem FaithfulOn.inj {T : Module.End κ V} {W : Submodule κ V} (h : FaithfulOn T W) :
    Set.InjOn T (W : Set V) := by
  intro v hv w hw e
  exact sub_eq_zero.mp (h _ (W.sub_mem hv hw) (by rw [map_sub,e,sub_self]))

theorem Stable.mean {W : Submodule κ V} {H : Subgroup G} (stable : Stable π H W)
    (A : OrbitGroup π) (le : A.H ≤ H) {w : V} (h : w ∈ W) : A.avg w ∈ W :=
  A.belongs _ _ (fun _ hg => stable _ (le hg) _ h)

def Switch (U Q : Subgroup G) (u : G) : Prop :=
  ∃ v ∈ Q, ∃ g, ∃ w ∈ Q, v * g * w = u ∧ (∀ a, a ∈ U ↔ g * a * g⁻¹ ∈ Q)

theorem opposite_kills (U Q : OrbitGroup π) {u : G} (h : Switch U.H Q.H u)
    {a : V} (fixed : a ∈ fixedVectors π Q.H) (zero : U.avg a = 0) :
    Q.avg (π u a) = 0 := by
  obtain ⟨v,hv,g,w,hw,rfl,e⟩ := h
  have he : π w a = a := fixed ⟨w,hw⟩
  rw [map_mul, Module.End.mul_apply,he,map_mul,Module.End.mul_apply,Q.right hv,
    U.transport Q g e,zero,map_zero]

theorem normal_crossing (U P Q : OrbitGroup π) (small : P.H ≤ U.H)
    {W : Submodule κ V} (stableP : Stable π P.H W) (stableQ : Stable π Q.H W)
    (forward : FaithfulOn P.avg (W ⊓ fixedVectors π Q.H))
    (back : FaithfulOn Q.avg (W ⊓ fixedVectors π P.H))
    (R : X → Module.End κ V) (he : Equivariant π R) (y : X)
    (holds : ∀ w ∈ W, R y w = w) (fixes : ∀ q ∈ Q.H, q • y = y)
    (geometry : ∀ u ∈ U.H, u ∉ P.H →
      Switch U.H Q.H u ∨ ∀ v, R y (R (u • y) v) = 0) :
    FaithfulOn U.avg (W ⊓ fixedVectors π Q.H) := by
  intro a ha zero
  have commute : ∀ v, R y (Q.avg v) = Q.avg (R y v) := by
    apply Q.commutes
    intro g hg v
    have k := he g y v
    rw [fixes g hg] at k
    exact k
  let T := (R y).comp Q.avg
  have off (u : G) (hu : u ∈ U.H) (hne : u ∉ P.H) : T (π u a) = 0 := by
    change R y (Q.avg (π u a)) = _
    rcases geometry u hu hne with hop | hsep
    · rw [opposite_kills U Q hop ha.2 zero, map_zero]
    have hst : R (u • y) (π u a) = π u a := (he u y a).trans (congrArg (π u) (holds _ ha.1))
    have k := hsep (π u a)
    rw [hst] at k
    rw [commute,k,map_zero]
  have kill : R y (Q.avg (P.avg a)) = 0 :=
    P.shrink U small T a (by rw [zero,map_zero]) off
  have hp := stableP.mean P le_rfl ha.1
  rw [holds _ (stableQ.mean Q le_rfl hp)] at kill
  exact forward _ ha (back _ ⟨hp,P.fixed _⟩ kill)

/-- Factor a double coset by absorption. No identity between opposite
averages or equality with the whole parahoric occurs in this argument. -/
theorem double_coset_switch {U Q L P D : Subgroup G} {n u : G}
    (left : ∀ d ∈ D, ∃ v ∈ Q, ∃ l ∈ L, ∃ p ∈ P, v*l*p = d)
    (right : ∀ d ∈ D, ∃ p ∈ P, ∃ l ∈ L, ∃ w ∈ Q, p*l*w = d)
    (back : ∀ p ∈ P, n⁻¹*p*n ∈ D) (fwd : ∀ p ∈ P, n*p*n⁻¹ ∈ Q)
    (levi : ∀ l ∈ L, n*l*n⁻¹ ∈ L)
    (norm : ∀ l ∈ L, ∀ q, q ∈ Q ↔ l*q*l⁻¹ ∈ Q)
    (swap : ∀ a, a ∈ U ↔ n*a*n⁻¹ ∈ Q)
    (dec : ∃ d ∈ D, ∃ e ∈ D, d*n*e = u) : Switch U Q u := by
  obtain ⟨d,hd,e,he,rfl⟩ := dec
  obtain ⟨v,hv,l,hl,p,hp,rfl⟩ := left d hd
  obtain ⟨t,ht,k,hk,w,hw,eq⟩ := right _ (D.mul_mem (back p hp) he)
  let q := n*t*n⁻¹
  let m := l*(n*k*n⁻¹)
  have hm : m ∈ L := L.mul_mem hl (levi k hk)
  refine ⟨v*(l*q*l⁻¹),Q.mul_mem hv ((norm l hl _).mp (fwd t ht)),m*n,w,hw,?_,?_⟩
  · calc
      _ = v*l*n*(t*k*w) := by unfold m q; group
      _ = _ := by rw [eq]; group
  intro a
  rw [swap,norm m hm (n*a*n⁻¹)]
  group

end CuspidalInduction
