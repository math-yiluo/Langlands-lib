import Langlands.Endoscopy.CoTempered.StarPresentationField

/-! # The scalar equation on a summand with fixed field data -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates MainDiagram
open scoped Classical
universe u g r i o w t v k a l e h f b j m n s n₁ f₁ j₁ q

/-- The scalar induction and its parameter constructions. -/
structure StarFieldEquationLemmas : Prop where
  presentation : StarPresentationFieldStatement.{u,g,r,i,o,t,v,k,a,l,e,h}
  field : StarFieldStatement.{u,g,max g r,i,o,t,v,k}
  source : StarSourceFieldStatement.{u,g,max g r,i,o,t,v,k,l}
  tensor : StarTensorStatement.{u,g,max g r,i,o,t,v,k}
  catalog : StarCatalogStatement.{t,v,k,i,g,max g r,o,u}
  branches : StarBranchesStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n,q}
  steps : StarStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n}
  initial : StarPacketInitialStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,q}
  shape : StarShapeStatement.{u,g,max g r,i,o,w,t,v,k}
  direct : DirectSumLStatement.{u}
  jacquet : StarStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n} ∧
    StarJacquetRules.{i,o,w,max o t,max ((max g r)+1) v,(max g r)+1}
  reducible : CompleteReducibilityStatement.{u}
  reduction : StarReductionStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max o t,e,h}
  select : StarSelectStatement.{u,g,max g r,i,o,t,v,k,a,l}
  existence : HighlyNonTemperedExistenceStatement.{t,v,k,i,g,max g r,o,a,l}
  removal : GoodPartReductionStatement.{u,g,max g r,i,o,t,v,k,a,l,e,h}
  gamma : SumGammaStatement.{u,u}
  induction : StarPacketFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max o t} ∧
    StarInductionStatement.{u,g,max g r,i,o,w,max o t,max (u+1) (g+1) (r+1) (i+1) (o+1) w t k l}
  chain : StarChainStatement.{w,max o t}
  scalar : StarScalarStatement.{u,g,max g r,i,o}
  good : StarGoodBlocksStatement.{u,g,max g r,i,o,w,t,v,k}
  values : GoodPartValuesStatement.{u,g,max g r,i,o,t,v,k}
  mixed : StarMixedActionStatement.{u,g,max g r,i,o,t,v,k,a}
  one : OneBlockStatement.{t,v,k,i,g,max g r,o,a}
  summand : StarSummandStatement.{u,g,max g r,i,o,t,v,k,a}

set_option maxHeartbeats 2000000 in
/-- For each inducing occurrence, obtain a marked summand satisfying the
scalar equation, with the chosen local field, segment models and paired map. -/
def StarFieldEquationStatement : Prop :=
  StarFieldEquationLemmas.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,n₁,f₁,j₁,q} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      U.Assigned → ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (_ : PacketCoordinates (L.table G.extension)), StandardRange (L.table G.extension) →
      ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
      (∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
          (starScope L G (A.domain (L.ops G.extension))),
        ∀ h co, Nonempty (StarRowInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n,q}
          L (G := G) U c h co)) →
      ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
        p.t = 1 → ∀ (j₀ : Fin p.t) (N : p.Counts), (L.ops G.extension).Realizes p N →
        A.Rows N j₀ → StarFieldDeletions.{u,g,r,i,o,t,v,k,a,l,e,h} L A N →
        ∀ d : ((L.table G.extension).packet p.residual).Occ,
        ∃ (I : StarInducing.{u,g,max g r,i,o,t,v,k} p) (Q : StarSource I S d)
          (Y : StarSelection (L.ops G.extension) N Q),
          A.domain (L.ops G.extension) Y.mark ∧
          ExistenceInputs N S Y.mark.ρ Y.X.factors.a Y.X.factors.b ∧ Y.X.Equation

end Langlands.Endoscopy.CoTempered
