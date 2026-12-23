import Langlands.Endoscopy.CoTempered.MixedPlaneSource
import Langlands.Endoscopy.CoTempered.MixedPrepared

/-! # Applying the marked smaller member to the inner plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f n f₁ j₁ b₁ e₁ j₂ m₁ s₁
set_option maxHeartbeats 3500000

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {names : MixedKeys.Names c} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts)
    {H : P.q.Counts} {base z : Key K}
    (A : MixedPlane (L.ops K) P.p N P.q H base z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual base A.d)

/-- One selected occurrence, with the ordered product and the marked
summand built using the same standard data. -/
structure Auxiliary (b : Λ) (U : c.blocks.WeilFamily) where
  sel : MixedSelect.FamilySelected I
  M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N sel.occ
  eq : M.b = b
  first : MixedProducts.FamilyFirst.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} sel M
  data : MixedMember.Prepared M U

variable {P N A I} {b : Λ} {U : c.blocks.WeilFamily}

/-- The choice of inducing occurrence precedes the construction of the
parameter and is independent of its representative. -/
theorem Source.auxiliary (B : Source.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U)
    (select : MixedSelectFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h})
    (embedding : MixedEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (lem : MixedMember.Preparation.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1) (packet : L.PacketInput c.key.G) :
    Nonempty (Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U) := by
  obtain ⟨sel⟩ := selection (P := P) (A := A) select packet hc I
  let Q := fun M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N sel.occ =>
    M.b = b ∧ MixedProducts.FamilyFirst.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} sel M
  have aux := MixedMember.prepare lem hc P N fixed (L.presents K c.pres.residual)
    (L.presents K P.p.residual) U B.infinitesimal B.label B.catalog sel.occ Q
  obtain ⟨M,⟨eq,first⟩,⟨data⟩⟩ := aux (by
    intro ψ param
    obtain ⟨M,eq,dim,rep,par,first⟩ := B.member embedding sel ψ param
    exact ⟨M,dim,rep,par,eq,first⟩)
  exact ⟨⟨sel,M,eq,first,data⟩⟩

variable (D : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U)

/-- The two analytic paths for the paired map at this summand. -/
def Auxiliary.Diagram : Prop :=
  ∃ column : StarColumn D.data.mark.hnt D.data.paired,
    StarPathsAt.{u,g,max g r,i,o,t,v,k,a,b₁,e₁,j₂,m₁,s₁} L P.p D.data.T column.maps

/-- The refined diagram and the good-type comparison give the smaller
packet step with strict decrease of the ambient degree. -/
theorem Auxiliary.mixed (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1)
    (packet : L.PacketInput c.key.G)
    (diagram : D.Diagram.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,b₁,e₁,j₂,m₁,s₁})
    (same : (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
      Nonempty (Same.{u,g,max g r,i,o,w,t,v,k,a,n,f₁,j₁} D.data.E ⟨D.sel.occ,D.data.j⟩ A)) :
    P.x.G.degree < c.key.G.degree ∧ StarPacketMixed (L.ops K) c.X := by
  obtain ⟨col,paths⟩ := diagram
  let Y : MixedPlaneLift.{u,g,r,i,o,w,t,v,k,a,l,n,f₁,j₁,b₁,e₁,j₂,m₁,s₁} L c C :=
    ⟨P.x,P.y,base,z,P.p,N,⟨D.sel.occ,D.data.j⟩,P.q,H,dual,fixed,hg,D.data.X,D.data.E,
      D.data.T,D.data.mark,D.data.paired,D.data.operator,col,paths,P.gl _,D.M.types,
      D.data.residual,D.data.generator,P.degree,A,same⟩
  exact Y.mixed hc packet

end Langlands.Endoscopy.CoTempered.MixedPlane
