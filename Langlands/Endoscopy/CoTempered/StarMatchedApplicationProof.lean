import Langlands.Endoscopy.CoTempered.StarMatchedApplication
import Langlands.Endoscopy.CoTempered.AubertRestrictionProof
import Langlands.Endoscopy.UntwistedGL.IdentityProof

/-! # Applying the matched induction and returning to the original packet

`starMatchedApplication` proves `StarMatchedApplicationStatement`. The
one-summand tests and the chart reduction run on the degree restriction
`StarBounded.cut G.degree L`; `StarBoundedDistinguishedStatement` and
`StarBoundedStatement` return both conclusions to `L`. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates GenericIntertwining
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q f₁ q₁ j₂ z₁ s₁ s₂ s₃ e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂

namespace StarMatchedApplication

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K}

/-- A one-factor presentation has residual key of strictly smaller degree:
the inserted GL block has positive dimension. -/
private theorem residual_lt (p : B.Presentation x) (one : p.t = 1) :
    p.residual.G.degree < x.G.degree := by
  have pos : 0 < (List.ofFn (fun j => B.C.dim (p.gl j))).sum := by
    apply List.sum_pos
    · intro n hn
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
      exact Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
    · intro h
      simpa [one] using congrArg List.length h
  rw [p.balance]
  omega
end

/-- Compatibility at a key in range: by Aubert restriction at the top degree
and by the lower-degree part of `PacketInput` below it. -/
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

end StarMatchedApplication

set_option maxHeartbeats 6000000 in
theorem starMatchedApplication :
    StarMatchedApplicationStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q,f₁,q₁,j₂,z₁,s₁,s₂,s₃,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂} := by
  intro lem V _ _ L G hp ht pair spec he std Λ S A U rows W _ names R F U' C models analysis Y hY diagrams
  obtain ⟨steps⟩ := lem.steps lem.matched L G hp ht pair spec A U rows W names models
  obtain ⟨packet,temp⟩ := lem.matched.restrict L G G.degree le_rfl
  have hp' : R.PacketInput G := packet hp
  have ht' : R.TemperedInput G := temp ht
  have hb' : StarTablePairings R G :=
    (lem.matched.rows.table lem.matched.rows.spectral lem.matched.rows.independence
      lem.matched.rules.criterion L G G.extension ht pair spec).1
  have he' : ∀ ψ, G.CoTempered ψ → (R.transfer G.extension).ECR2 (G.key ψ) :=
    fun ψ co => (lem.action L G.degree (G.key ψ) le_rfl).1 (he ψ co)
  have ha : U'.Assigned := (lem.matched.rows.family U).1.mpr rows.assigned
  have std' : StandardRange (R.table G.extension) :=
    ⟨std.dualDim, std.emptyDet, std.pairDet, std.discriminant, std.sign, std.range⟩
  let O := R.ops G.extension
  obtain ⟨factors,normalized,swap⟩ := lem.assembly lem.geometry (UntwistedGL.identity.{t,b₁}).1
    (UntwistedGL.identity.{t,b₁}).2.1 R G hp' ht' he' U' ha C F.M std' analysis Y hY
  have row := lem.swap R G hp' ht' hb' U' ha
  have tests (x : Key G.extension) (hx : InRange G x) (p : (R.table G.extension).Presentation x)
      (one : p.t = 1) (N : p.Counts) (real : O.Realizes p N) :
      HasStarTests.{u,g,max g r,i,o,t,v,k,a} O p N ∧
      ∀ D : O.Splitting p N, O.Distinguished p N D := by
    obtain ⟨Z,_⟩ := swap x hx p
    have lt := (StarMatchedApplication.residual_lt p one).trans_le hx.bound
    have mf := (row p.residual lt.le Z.co (Or.inr lt)).1
    obtain ⟨test,act⟩ := lem.tests lem.field R G hp' F C std' W names steps x hx p one N real
      (diagrams x hx p one N real) (normalized x hx p).1 mf
    exact ⟨test,act (row x hx.bound hx.2 hx.1).1⟩
  constructor
  · intro x hx
    apply (lem.action L G.degree x hx.bound).2
    intro p one N real
    exact (tests x hx p one N real).2
  intro ψ co
  apply ((lem.bound L G.degree G.extension).2 (G.key ψ) le_rfl).mp
  have dual : ∀ (x : Key G.extension) (hx : InRange G x),
      DualInduction (U'.source x hx.bound hx.2) U'.J O := by
    intro x hx
    apply (row x hx.bound hx.2 hx.1).2.1
    intro p
    obtain ⟨Z, _⟩ := swap x hx p
    exact ⟨Z⟩
  let stages : MaximalTests O := DiagramStages.{t,v,k,i,g,max g r,o,a,s,z₃,i,u} O G U'
  have top : InRange G (G.key ψ) := ⟨Or.inl rfl,co⟩
  apply lem.reduction R G ψ co U' hp' ht' hb' ha (dual _ top)
  refine lem.charts O G stages C Y factors ?_ (G.key ψ) top
  intro x hx
  have info := row x hx.bound hx.2 hx.1
  refine ⟨StarMatchedApplication.compatibleAt aubertRestriction R G hp' U' ha x hx (dual x hx),
    info.1, ?_⟩
  intro p
  obtain ⟨norm,ext⟩ := normalized x hx p
  refine ⟨norm,ext,?_⟩
  intro one N real D
  obtain ⟨Z,hz⟩ := swap x hx p
  exact info.2.2 p N D one real Z (hz one) (tests x hx p one N real).1

end Langlands.Endoscopy.CoTempered
