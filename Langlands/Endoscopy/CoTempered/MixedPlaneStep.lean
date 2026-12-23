import Langlands.Endoscopy.CoTempered.MixedPlaneAuxiliary
import Langlands.Endoscopy.CoTempered.MixedPlaneBranch

/-! # The packet step in case (c) with the inner packet indexed directly -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁
set_option maxHeartbeats 4500000

set_option linter.checkUnivs false in
/-- Selection and the two comparison arguments share the same theorem on
standard modules. -/
structure StepLemmas : Prop where
  select : MixedSelectFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  embedding : MixedEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h}
  inducing : MixedInducingStatement.{u,g,max g r,i,o,w,t,v,k,a,l}
  models : MixedModelsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
  member : MixedMemberStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
  branch : BranchLemmas.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,f,j₁,z₂,uc,ul}

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {names : MixedKeys.Names c} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)} {N : P.p.Counts}
    {H : P.q.Counts} {base z : Key K}
    {A : MixedPlane (L.ops K) P.p N P.q H base z (MixedShift.replacement c.X C dual hρ hg).blocks}
    {I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual base A.d}
    {b : Λ} {U : c.blocks.WeilFamily}
    (D : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U)

/-- Inputs used only for good type, including the second ordered product
at the actual smaller ambient member. -/
structure Crossing where
  second : MixedProducts.FamilySecond.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂}
    D.sel D.M D.data.X (N.matchOcc ⟨D.sel.occ,D.data.j⟩)
  T : MixedPairing.Comparison (L.transfer K) P.y P.x
  marked : FamilyMarked A I T
  read : ∀ v, I.run.U.symm ⟨((L.table K).P P.y).group,v⟩ =
    ⟨((L.table K).P P.x).group,T.dual v⟩
  factors : MixedBranch.Factors.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
    (p := P.p) (hρ := hρ) (hg := hg) D.data.E T

/-- Both types use a column and paths. Only good type uses a second
product model and a marked sign comparison. -/
structure Realization : Prop where
  diagram : D.Diagram.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,b₁,e₁,j₂,m₁,s₁}
  good : (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
    Nonempty (Crossing.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul} D)

/-- Form the same-type data using the original basis, so that the shape
of the hatted block supplied by preparation is already on the right line. -/
theorem Auxiliary.ofProducts (B : Source.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U)
    (lem : BranchLemmas.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,f,j₁,z₂,uc,ul})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1) (packet : L.PacketInput c.key.G)
    (models : Realization.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D) :
    P.x.G.degree < c.key.G.degree ∧ StarPacketMixed (L.ops K) c.X := by
  apply D.mixed.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁} hc fixed packet models.diagram
  intro good
  obtain ⟨G⟩ := models.good good
  let basis := JacquetBasisA.ofFamily (C := C) U (L.presents K c.pres.residual) B.infinitesimal B.label
  exact G.marked.branch lem hc fixed D.sel D.M D.data.E D.data.mark D.data.factors
    D.data.residual D.data.line D.data.kept basis D.eq D.data.shape D.first G.second G.read G.factors

/-- The smaller packet step, and hence the scalar equation, in case (c). -/
theorem Source.mixed (B : Source.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U)
    (lem : StepLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1) (packet : L.PacketInput c.key.G)
    (models : ∀ D : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U,
      Realization.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D) :
    P.x.G.degree < c.key.G.degree ∧ StarPacketMixed (L.ops K) c.X ∧ c.X.D.Equation := by
  obtain ⟨D⟩ := B.auxiliary lem.select lem.embedding
    ⟨lem.inducing,lem.models,lem.branch.standard,lem.member⟩ hc fixed packet
  obtain ⟨lt,mixed⟩ := D.ofProducts B lem.branch hc fixed packet (models D)
  exact ⟨lt,mixed,mixed.equation⟩

end Langlands.Endoscopy.CoTempered.MixedPlane
