import Langlands.Endoscopy.CoTempered.StarPresentationField
import Langlands.Endoscopy.CoTempered.PacketMarked

/-! # Scalar tests from the packet steps and the marked diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates MainDiagram
open scoped Classical
universe u g r i o w t v k a l e h z j d m n

/-- Implications for selecting the summand, removing bad blocks and
applying scalar induction once the packet steps have been constructed. -/
structure StarFieldTestLemmas : Prop where
  presentation : StarPresentationFieldStatement.{u,g,r,i,o,t,v,k,a,l,e,h}
  field : StarFieldStatement.{u,g,max g r,i,o,t,v,k}
  source : StarSourceFieldStatement.{u,g,max g r,i,o,t,v,k,l}
  tensor : StarTensorStatement.{u,g,max g r,i,o,t,v,k}
  catalog : StarCatalogStatement.{t,v,k,i,g,max g r,o,u}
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

/-- Standard rows and diagram inputs for the same one-factor realization.
Only selected summands in the given field domain need a marked diagram. -/
structure StarOneDiagram {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {K : Option (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table K) S)
    {x : Key K} {p : (L.table K).Presentation x} (N : p.Counts) : Prop where
  standard : ∃ j₀, A.Rows N j₀
  deletion : StarFieldDeletions.{u,g,r,i,o,t,v,k,a,l,e,h} L A N
  marked : ∀ {y : ((L.table K).packet p.residual).Occ}
    {I : StarInducing.{u,g,max g r,i,o,t,v,k} p} {Q : StarSource I S y}
    (Y : StarSelection (L.ops K) N Q), A.domain (L.ops K) Y.mark →
    ExistenceInputs N S Y.mark.ρ Y.X.factors.a Y.X.factors.b →
    PacketSeries.AtKey.{u,g,r,i,o,t,v,k,a,l,z,j,d,m,n} Y.mark Y.paired

set_option maxHeartbeats 3000000 in
/-- Apply the marked diagram to the equation on each inducing occurrence,
then read the distinguished action in every summand splitting. -/
def StarFieldTestsStatement : Prop :=
  StarFieldTestLemmas.{u,g,r,i,o,w,t,v,k,a,l,e,h} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)), L.PacketInput G →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (_ : PacketCoordinates (L.table G.extension)), StandardRange (L.table G.extension) →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
      StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))) →
    ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (L.ops G.extension).Realizes p N →
      StarOneDiagram.{u,g,r,i,o,t,v,k,a,l,e,h,z,j,d,m,n} L A N →
      Normalized (L.ops G.extension) p → ((L.table G.extension).packet p.residual).MultiplicityFree →
      HasStarTests.{u,g,max g r,i,o,t,v,k,a} (L.ops G.extension) p N ∧
      (((L.table G.extension).packet x).MultiplicityFree →
        ∀ D : (L.ops G.extension).Splitting p N, (L.ops G.extension).Distinguished p N D)

end Langlands.Endoscopy.CoTempered
