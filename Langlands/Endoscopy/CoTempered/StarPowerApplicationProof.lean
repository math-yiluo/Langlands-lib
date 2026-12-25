import Langlands.Endoscopy.CoTempered.StarPowerApplication

/-! # Combining the operator normalization and the bounded induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered GenericIntertwining
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open PacketTable.Transfers NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open ECR Packet.BlockProjection Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂ f b d₁ j m n q f₁ q₁ j₂ z₁ s₂ s₃ h₀ j₀ p₀ z₀ z₄ z₅

set_option maxHeartbeats 8000000 in
theorem starPowerApplication : StarPowerApplicationStatement.{u,g,r,i,o,w,t,v,k,a,l,s,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂,f,b,d₁,j,m,n,q,f₁,q₁,j₂,z₁,s₂,s₃,h₀,j₀,p₀,z₀,z₄,z₅} := by
  intro applyOrdered lem normalization orbital matching odd separation steps joint row table powers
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
  refine applyOrdered lem L G packet temp pair endpoint std A U rows.coordinates rows.assigned
    star virt W names M I order Y analysis ?_ diagrams
  intro inputs
  refine steps joint row table powers initial mvw moves packing bounded L G temp pair spec A U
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

end Langlands.Endoscopy.CoTempered
