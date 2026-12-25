import Langlands.Endoscopy.CoTempered.StarComponentApplication
import Langlands.Endoscopy.CoTempered.PacketChartsProof
import Langlands.Endoscopy.UntwistedGL.IdentityProof

/-! # The component input and the two ordered scalar actions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered GenericIntertwining
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open PacketTable.Transfers NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open ECR Packet.BlockProjection Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂ f b d₁ j m n q f₁ q₁ j₂ z₁ s₂ s₃ h₀ j₀ p₀ z₀ z₄ z₅

namespace StarComponentApplication
section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K}

/-- The residual of a one-block presentation has strictly smaller degree: by
`balance`, twice the block dimension, a product of positive factors, is added
to it. -/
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
end StarComponentApplication

set_option maxHeartbeats 11000000 in
theorem starComponentApplication : StarComponentApplicationStatement.{u,g,r,i,o,w,t,v,k,a,l,s,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂,f,b,d₁,j,m,n,q,f₁,q₁,j₂,z₁,s₂,s₃,h₀,j₀,p₀,z₀,z₄,z₅} := by
  intro lem normalization orbital matching odd separation steps joint powers
    initial mvw moves packing bounded V _ _ L G packet temp pair endpoint std Λ S A U rows star virt
    spec W _ names R F U' C M I data Y analysis models diagrams
  have norm {x : Key G.extension} (p : (R.table G.extension).Presentation x)
      (P : OrderedNormalization.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} F (R.ops G.extension) p) :=
    normalization.2 orbital matching (B := R.table G.extension)
      (D := R.transfer G.extension) endpoint F (R.ops G.extension) p P I
  have order : OrderedSwap.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,m,n} R G U' F M I := by
    refine ⟨data.duality,data.rows,data.fibers,data.terminal,?_,?_⟩
    · intro x hx p
      exact norm p (data.operators x hx p).some
    · intro x hx p co X Y q ht h matchGL
      obtain ⟨induced,charts⟩ := data.pairs x hx p co q ht h matchGL
      exact ⟨induced,fun one => norm q (charts one).some⟩
  obtain ⟨cutPacket,cutTemp⟩ := lem.restrict L G G.degree le_rfl
  have hp' : R.PacketInput G := cutPacket packet
  have ht' : R.ComponentTemperedInput G := cutTemp temp
  have hb' : StarTablePairings R G := by
    intro H le φ hφ
    obtain ⟨hi,hs⟩ := pair H le φ hφ
    constructor
    · exact fun _ _ e => Subtype.ext (hi e)
    · intro χ
      obtain ⟨j,hj⟩ := hs χ
      exact ⟨⟨j,le⟩,hj⟩
  obtain ⟨ha,hs,hv⟩ := lem.family U
  have ha' : U'.Assigned := ha.mpr rows.assigned
  obtain ⟨he',orderedAnalysis,residual⟩ := lem.transfer lem.order lem.image lem.lifting R G ht' endpoint
    U' ha' (hs.mpr star) (hv.mpr virt) C F M I order
  have std' : StandardRange (R.table G.extension) :=
    ⟨std.dualDim, std.emptyDet, std.pairDet, std.discriminant, std.sign, std.range⟩
  let O := R.ops G.extension
  obtain ⟨factors,normalized,swap⟩ := lem.assembly lem.geometry (UntwistedGL.identity.{t,b₁}).1
    (UntwistedGL.identity.{t,b₁}).2.1 R G hp' ht' he' U' ha' C F.M std' orderedAnalysis Y analysis
  have row := lem.row R G hp' ht' hb' U' ha'
  have compatible : ∀ (x : Key G.extension), InRange G x → O.Compatible x := by
    intro x hx
    apply (row x hx.bound hx.2 hx.1).2.1
    intro p
    obtain ⟨Z, _⟩ := swap x hx p
    exact ⟨Z⟩
  have inputs : StarComponentInputs R G U' :=
    ⟨hp',ht',hb',ha',he',residual,normalized,fun x hx => (row x hx.bound hx.2 hx.1).1,compatible⟩
  have supply : Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t}
      (R.ops G.extension) S W (starScope R G (F.domain (R.ops G.extension)))) := by
    refine steps.2.2 joint powers initial mvw moves packing bounded L G temp pair spec A U
      rows W names ?_
    intro c onto Z
    let _ := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    obtain ⟨J,⟨P⟩,branch⟩ := models inputs c onto Z
    refine ⟨J,⟨⟨P.tower,P.finite,P.nonzero,P.rank,P.signs,P.regular,P.action,P.lower,
      P.diagrams,?_⟩⟩,branch⟩
    intro jac actual code
    refine odd separation Z.M (F := c.X.D.factors) c.T.base c.blocks.basis Z.catalog
      (R.presents G.extension) ?_ (fun x => ⟨(Z.coordinates x.key).some,Z.tempered _ x.tempered _⟩)
      jac code (P.pairs jac actual code)
    have injective {K : Option (Quadratic V)} (x : Key K) (le : x.G.degree ≤ G.degree) (ht : x.G.Tempered x.ψ) :
        Function.Injective ((R.table K).packet x).pairing := by
      obtain ⟨H,rfl,φ⟩ := x
      exact (inputs.pairings H le φ ht).1
    exact fun x => injective x.key x.occ.property x.tempered
  obtain ⟨packetSteps⟩ := supply
  have tests (x : Key G.extension) (hx : InRange G x) (p : (R.table G.extension).Presentation x)
      (one : p.t = 1) (N : p.Counts) (real : O.Realizes p N) :
      HasStarTests.{u,g,max g r,i,o,t,v,k,a} O p N ∧
      ∀ D : O.Splitting p N, O.Distinguished p N D := by
    obtain ⟨Z,_⟩ := swap x hx p
    have lt := (StarComponentApplication.residual_lt p one).trans_le hx.bound
    have mf := (row p.residual lt.le Z.co (Or.inr lt)).1
    obtain ⟨test,act⟩ := lem.tests lem.field R G hp' F C std' W names packetSteps x hx p one N real
      (diagrams inputs x hx p one N real) (normalized x hx p).1 mf
    exact ⟨test,act (row x hx.bound hx.2 hx.1).1⟩
  constructor
  · intro x hx
    apply (lem.action L G.degree x hx.bound).2
    intro p one N real
    exact (tests x hx p one N real).2
  intro ψ co
  apply ((lem.bound L G.degree G.extension).2 (G.key ψ) le_rfl).mp
  let stages : MaximalTests O := DiagramStages.{t,v,k,i,g,max g r,o,a,s,z₃,i,u} O G U'
  have top : InRange G (G.key ψ) := ⟨Or.inl rfl,co⟩
  apply lem.reduction R G ψ co U' hp' ht' hb' ha' (compatible _ top)
  refine packetCharts O G stages C Y factors ?_ (G.key ψ) top
  intro x hx
  have info := row x hx.bound hx.2 hx.1
  refine ⟨compatible x hx,info.1,?_⟩
  intro p
  obtain ⟨norm,ext⟩ := normalized x hx p
  refine ⟨norm,ext,?_⟩
  intro one N real D
  obtain ⟨Z,hz⟩ := swap x hx p
  exact info.2.2 p N D one real Z (hz one) (tests x hx p one N real).1

end Langlands.Endoscopy.CoTempered
