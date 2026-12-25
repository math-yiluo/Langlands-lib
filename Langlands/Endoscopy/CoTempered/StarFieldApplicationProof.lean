import Langlands.Endoscopy.CoTempered.StarFieldApplication
import Langlands.Endoscopy.CoTempered.AubertRestrictionProof
import Langlands.Endoscopy.UntwistedGL.IdentityProof

/-! # From the common-field comparison to scalar action -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates GenericIntertwining
open scoped Classical
universe u g r i o w t v k a l e h f b j m n s n₁ f₁ j₁ q z b₁ v₁ v₂ z₁ j₂ m₂ n₂

namespace StarFieldComparisons

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K}

private theorem single {n : ℕ} (f : Fin n → ℕ) (h : n = 1) (j : Fin n) :
    (List.ofFn f).sum = f j := by
  subst n
  fin_cases j
  simp

private theorem residual_lt (p : B.Presentation x) (one : p.t = 1) :
    p.residual.G.degree < x.G.degree := by
  rw [p.balance, single _ one ⟨0, by omega⟩]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide)
    (Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)))
end

private theorem compatibleAt (restriction : AubertRestrictionStatement.{t,v,k,i,g,r,o,a,s})
    {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (hp : L.PacketInput G) {K : Option (Quadratic V)}
    (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} (L.table K) G.degree) (ha : U.Assigned)
    (x : Key K) (hx : InRange G x)
    (hd : DualInduction (U.source x hx.bound hx.2) U.J (L.ops K)) :
    (L.ops K).Compatible x := by
  obtain ⟨H, eq, ψ⟩ := x
  subst K
  have loc : H = G ∨ H.degree < G.degree := hx.1
  rcases loc with rfl | lt
  · exact (restriction.2 L H ψ _ U.J (ha _ _ _)).2 hp hd
  · exact (hp.2 H lt ψ).2.1

end StarFieldComparisons

set_option maxHeartbeats 5000000 in
/-- Distinguished action on every splitting of a realized one-factor
presentation in range, and the scalar relation at every co-tempered
parameter of the given group, from the listed implications and comparisons. -/
theorem starFieldApplication :
    StarFieldApplicationStatement.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,n₁,f₁,j₁,q,z,b₁,v₁,v₂,z₁,j₂,m₂,n₂} := by
  intro lem V _ _ L G hp ht hb he U ha C Λ S A W dec std analysis Y hY H
  let R := L.ops G.extension
  obtain ⟨factors,normalized,swap⟩ := lem.assembly lem.geometry (UntwistedGL.identity.{t,b₁}).1
    (UntwistedGL.identity.{t,b₁}).2.1 L G hp ht he U ha C A.M std analysis Y hY
  have row := lem.swap L G hp ht hb U ha
  have tests (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (one : p.t = 1) (N : p.Counts) (real : R.Realizes p N) :
      HasStarTests.{u,g,max g r,i,o,t,v,k,a} R p N := by
    have packet : L.PacketInput x.G := by
      rcases hx.1 with eq | lt
      · rw [eq]
        exact hp
      · exact ⟨fun ψ _ => hp.2 x.G lt ψ, fun J h => hp.2 J (h.trans lt)⟩
    obtain ⟨Z,_⟩ := swap x hx p
    have lt := (StarFieldComparisons.residual_lt p one).trans_le hx.bound
    have mf := (row p.residual lt.le Z.co (Or.inr lt)).1
    obtain ⟨⟨j₀,hr⟩,del⟩ := H.standard x hx p one N real
    intro d
    obtain ⟨I,Q,T,dom,ex,eqn⟩ := lem.equation lem.field L G hp U ha A C std W H.labels H.rows
      x hx p one j₀ N real hr del d
    obtain ⟨col,act⟩ := lem.mixed lem.product L T.mark T.paired packet (by rw [T.index]; exact T.operator)
      (normalized x hx p).1 mf (H.mixed x hx p N real T dom ex)
    exact ⟨T.s,T.X,T.key,col.maps,T.diagram col.maps rfl,act eqn⟩
  constructor
  · intro x hx p one N real D
    exact ((lem.field.summand R p).2 N D (row x hx.bound hx.2 hx.1).1).2 (tests x hx p one N real)
  intro ψ co
  have dual : ∀ (x : Key G.extension) (hx : InRange G x),
      DualInduction (U.source x hx.bound hx.2) U.J R := by
    intro x hx
    apply (row x hx.bound hx.2 hx.1).2.1
    intro p
    obtain ⟨Z, _⟩ := swap x hx p
    exact ⟨Z⟩
  let stages : MaximalTests R := DiagramStages.{t,v,k,i,g,max g r,o,a,s,z,i,u} R G U
  have top : InRange G (G.key ψ) := ⟨Or.inl rfl,co⟩
  apply lem.reduction L G ψ co U hp ht hb ha (dual _ top)
  refine lem.charts R G stages C Y factors ?_ (G.key ψ) top
  intro x hx
  have info := row x hx.bound hx.2 hx.1
  refine ⟨StarFieldComparisons.compatibleAt aubertRestriction L G hp U ha x hx (dual x hx),
    info.1, ?_⟩
  intro p
  obtain ⟨norm,ext⟩ := normalized x hx p
  refine ⟨norm,ext,?_⟩
  intro one N real D
  obtain ⟨Z,hz⟩ := swap x hx p
  exact info.2.2 p N D one real Z (hz one) (tests x hx p one N real)

end Langlands.Endoscopy.CoTempered
