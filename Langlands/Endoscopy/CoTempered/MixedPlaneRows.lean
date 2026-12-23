import Langlands.Endoscopy.CoTempered.MixedPlaneRow
import Langlands.Endoscopy.CoTempered.MixedPlaneLine
import Langlands.Endoscopy.CoTempered.MixedPlaneTable

/-! # From the two split-plane rows to the mixed packet equation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁
set_option maxHeartbeats 4800000

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {names : MixedKeys.Names c} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))
    {j : Fin P.q.t} (D : InnerKeys P.q j)

/-- Bounds and group data used before choosing an inducing occurrence. -/
structure Conditions : Prop where
  base : D.base.G = Index.splitEven 0
  dim : (L.table K).C.dim (P.q.gl j) = 1
  range : StandardRange (L.table K)
  parity : LineParity (L.table K)
  split : BinaryPairingStatement.{g,max g r,i,o}
  binary : BinaryTempered V
  bound : BinaryBound (L.table K)
  point : (L.table K).TrivialEndpoint
  temp : L.ComponentTemperedInput c.key.G
  norm : PacketCoordinates.Normalized (L.ops K) P.p

variable {P D} {N : P.p.Counts} {H : P.q.Counts}
    {b : Λ} {U : c.blocks.WeilFamily}

/-- The actual table and second product at the member prepared from the first
product. Its sign at the plane coordinate is a consequence of the table. -/
structure AtMember (D : InnerKeys P.q j)
    {A : MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks}
    {I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual D.base A.d}
    (Y : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U) where
  diagram : Y.Diagram.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,b₁,e₁,j₂,m₁,s₁}
  T : MixedPairing.Comparison (L.transfer K) P.y P.x
  table : TableModel D A I T
  second : MixedProducts.FamilySecond.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂}
    Y.sel Y.M Y.data.X (N.matchOcc ⟨Y.sel.occ,Y.data.j⟩)
  factors : MixedBranch.Factors.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
    (p := P.p) (hρ := hρ) (hg := hg) Y.data.E T

theorem Conditions.good (E : Conditions P D) :
    (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) :=
  D.originalGood (P := P) E.range E.parity E.base E.dim

/-- Form the comparison with the realized counts for the dual presentation. -/
def Conditions.models (E : Conditions P D) (R : Row.{u,g,max g r,i,o,w,t,v,k,a,l,h} P D N H)
    (real : (L.ops K).Realizes P.q H) :
    MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks :=
  R.models E.split E.binary E.bound E.point E.temp E.range E.base E.dim E.good real E.norm

/-- The standard rows must use the given torus weight and the two realized
correspondences. Their source data and tables refer to this same comparison. -/
def Conditions.Rows (E : Conditions P D) (weight : D.Weight) : Prop :=
  ∀ (N : P.p.Counts) (H : P.q.Counts), (L.ops K).Realizes P.p N →
    ∀ real : (L.ops K).Realizes P.q H,
    ∃ (R : Row.{u,g,max g r,i,o,w,t,v,k,a,l,h} P D N H) (b : Λ) (U : c.blocks.WeilFamily),
      R.weight = weight ∧
      Nonempty (Source.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N (E.models R real) R.I b U) ∧
      ∀ Y : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N (E.models R real) R.I b U,
        Nonempty (AtMember.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D Y)

/-- The two smaller correspondences come from packet induction. The table
supplies the crossing without an extra plane sign hypothesis. -/
theorem Conditions.mixed (E : Conditions P D)
    (lem : StepLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1) (packet : L.PacketInput c.key.G)
    {weight : D.Weight}
    (rows : E.Rows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} weight) :
    P.x.G.degree < c.key.G.degree ∧ StarPacketMixed (L.ops K) c.X ∧ c.X.D.Equation := by
  obtain ⟨⟨N,hn⟩,⟨H,hh⟩⟩ := counts P packet
  obtain ⟨R,b,U,_,⟨B⟩,member⟩ := rows N H hn hh
  apply B.mixed.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} lem hc fixed packet
  intro Y
  obtain ⟨M⟩ := member Y
  exact ⟨M.diagram,fun good => M.table.crossing B Y packet E.dim good M.second M.factors⟩

end Langlands.Endoscopy.CoTempered.MixedPlane
