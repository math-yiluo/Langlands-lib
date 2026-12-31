import Langlands.Representation.CuspidalInduction.RayRoute
/-! A geometric normal test suffices for the Jacquet argument. The
normal test sees only the support set and the action, not the values of
the projections or the isotypic subspace. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact
universe u v w
variable {G : Type u} [Group G] {T : Type v} {V : Type w}
    [AddCommGroup V] [Module κ V] {P : T → Module.End κ V}
    {face : T → T → Prop} {seg : T → T → Set T}

theorem Consistent.support_segment (c : Consistent face seg P) {x z : T}
    (hit : ∃ v, P z (P x v) ≠ 0) : seg x z ⊆ Function.support P := by
  obtain ⟨v,hv⟩ := hit
  intro t ht e
  apply hv
  rw [← c.convex x z t ht,e]
  simp

section
variable [TopologicalSpace G] [MulAction G T] {K : T → Subgroup G}
    {F : FlatModel K} {x : T} {U Q : Subgroup G}

def FlatModel.Route.Geometry (D : F.Route x U Q) (seg : T → T → Set T) (S : Set T) : Prop :=
  ∀ i, ∀ m ∈ D.normal i ⊓ K (D.pt (i+1)), m ∉ D.normal i ⊓ K (D.pt i) →
    seg (m • D.pt i) (D.pt i) ⊆ S →
    Switch (D.normal i ⊓ K (D.pt (i+1))) (D.opposite i ⊓ K (D.pt i)) m

theorem FlatModel.Route.clear {Z : Type (max u uk)} [AddCommGroup Z] [Module κ Z]
    {P : T → Module.End κ Z} (D : F.Route x U Q) (h : D.Geometry seg (Function.support P))
    (c : Consistent face seg P) : D.Clear P :=
  fun i m hm ne hit => h i m hm ne (c.support_segment hit)

def FlatCover.Exits (C : FlatCover K) (top : Set (Set T)) (seg : T → T → Set T)
    (S : Set T) (proper : Set (Subgroup G)) : Prop :=
  ∀ c ∈ top, ∀ t ∈ c, ∀ A ∈ C.offers c,
    ∃ U ∈ proper, ∃ Q : Subgroup G, ∃ D : A.Route t U Q, D.Geometry seg S

end

namespace FlatCover
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [MulAction G T] {K : T → Subgroup G} [∀ x, CompactSpace (K x)]
    {W : Type (max u uk)} [AddCommGroup W] [Module κ W] {π : Representation κ G W}
    {R : T → Module.End κ W} (C : FlatCover K)
    {top : Set (Set T)} {proper : Set (Subgroup G)}

theorem zero_on_top (units : ∀ z, InvertibleProOrder κ (K z)) (smooth : IsSmooth π) (prop : C.Propagates units smooth R top)
    (c : Consistent face seg R) (equiv : Equivariant π R)
    (central : ∀ z, Central (π.comp (K z).subtype) (R z))
    (fix : ∀ z, K z ≤ MulAction.stabilizer G z)
    (exit : C.Exits top seg (Function.support R) proper)
    (cus : ∀ U ∈ proper, Subsingleton (Jacquet.Coinvariants π U)) :
    ∀ B ∈ top, ∀ x ∈ B, R x = 0 := by
  intro B hb x hx
  by_contra hn
  have hit : ∃ v, R x v ≠ 0 := by
    by_contra! he
    exact hn (LinearMap.ext he)
  obtain ⟨v,hv⟩ := hit
  obtain ⟨M,sm,le,_⟩ := (central x).full.detect (units x) smooth
    (show R x v ∈ (R x).range from ⟨v,rfl⟩) hv
  obtain ⟨A,ha,hxa,N,sn,sub,all⟩ := prop B hb x hx M sm le
  obtain ⟨U,hu,Q,D,geo⟩ := exit B hb x hx A ha
  have nz : (A.atPt x hxa).part (units _) smooth N ≠ ⊥ := by
    intro e
    rw [e] at sub
    exact sm.1 (bot_unique sub)
  exact D.not_cuspidal units sn equiv c.idem fix all (D.clear geo c) hxa nz (cus U hu)

end FlatCover
end CuspidalInduction
