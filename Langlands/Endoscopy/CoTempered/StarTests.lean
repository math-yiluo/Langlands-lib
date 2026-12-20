import Langlands.Endoscopy.CoTempered.StarReduction
import Langlands.Endoscopy.CoTempered.StarDiagram

/-! # Scalar tests on one-block stages of a local system -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MainDiagram
open scoped Classical

universe u g r i o w t v k a l d e h f b j m n

/-- The analytic inputs on a key whose extension is identified with the table
field by an equality, as happens at an intermediate one-block stage. -/
def StarPathsAt {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    {K : Option (Quadratic V)} {x : Key K} (p : (L.table K).Presentation x)
    {X : StarData.{u,g,r,i,o}} (T : StarKeyData X (L.table K) p) (M : StarMaps X) : Prop := by
  letI := X.nonarchimedean
  cases x with
  | mk G eq ψ =>
    subst K
    exact ∃ _ : SecondCountableTopology X.G, StarPaths.{u,g,r,i,o,t,v,k,a,f,b,j,m,n} L G ψ p T M

/-- Common data for the reduction and diagram calculations at one stage.
The marked summand and its scalar equation are not part of the inputs. -/
structure StarStage {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {K : Option (Quadratic V)} {x : Key K}
    (p : (L.table K).Presentation x) (N : p.Counts) where
  Λ : Type l
  S : StandardModules.{g,max g r,l} Λ
  W : Type w
  [dec : DecidableEq W]
  ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S
  catalog : BlockTraceCatalog (L.table K)
  steps : StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,d} (L.ops K) S W ok
  inducing : ((L.table K).packet p.residual).Occ → StarInducing.{u,g,max g r,i,o,t,v,k} p
  source : ∀ z, StarSource (inducing z) S z
  existence : ∀ z, ExistenceInputs N S (source z).ρ (inducing z).F.a (inducing z).F.b
  pure : ∀ z (U : StarSelection (L.ops K) N (source z)),
    ((L.table K).P p.residual).bad = 0 → U.mark.PureCoordinates W ok
  removal : ∀ z (U : StarSelection (L.ops K) N (source z)),
    ((L.table K).P p.residual).bad ≠ 0 →
      Nonempty (StarRemoval.{u,g,max g r,i,o,w,t,v,k,a,l,e,h} U.mark W ok)
  paths : ∀ z (U : StarSelection (L.ops K) N (source z)),
    ∃ C : StarColumn U.mark.hnt U.paired,
      StarPathsAt.{u,g,max g r,i,o,t,v,k,a,f,b,j,m,n} L p U.key C.maps

/-- The reductions and diagram results used by the one-block argument. -/
structure StarLemmas : Prop where
  reduction : StarReductionStatement.{u,g,max g r,i,o,w,t,v,k,a,l,d,e,h}
  select : StarSelectStatement.{u,g,max g r,i,o,t,v,k,a,l}
  existence : HighlyNonTemperedExistenceStatement.{t,v,k,i,g,max g r,o,a,l}
  removal : GoodPartReductionStatement.{u,g,max g r,i,o,t,v,k,a,l,e,h}
  gamma : SumGammaStatement.{u,u}
  induction : StarPacketFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,d} ∧
    StarInductionStatement.{u,g,max g r,i,o,w,d,max (u+1) (g+1) (r+1) (i+1) (o+1) w t k l}
  chain : StarChainStatement.{w,d}
  scalar : StarScalarStatement.{u,g,max g r,i,o}
  good : StarGoodBlocksStatement.{u,g,max g r,i,o,w,t,v,k}
  values : GoodPartValuesStatement.{u,g,max g r,i,o,t,v,k}
  mixed : StarMixedActionStatement.{u,g,max g r,i,o,t,v,k,a}
  one : OneBlockStatement.{t,v,k,i,g,max g r,o,a}
  summand : StarSummandStatement.{u,g,max g r,i,o,t,v,k,a}
  diagram : StarDiagramStatement.{u,g,r,i,o,t,v,k,a,l,f,b,j,m,n}
  image : SelectedApplicationStatement.{u,g,r,i,o}
  standard : SelectedStandardStatement.{u,g,max g r,i,o,max g r}
  classicalDiagram : ClassicalDiagramStatement.{u,g,max g r,i,o,t,v,k,a,f,b,j,m,n}

/-- Produce the tests on exactly the given splitting indices and deduce the
character action on a distinguished summand for every inducing occurrence. -/
def StarTestsStatement : Prop :=
  StarLemmas.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G →
    ∀ {K : Option (Quadratic V)} {x : Key K} (p : (L.table K).Presentation x)
      (N : p.Counts), (x.G = G ∨ x.G.degree < G.degree) → (L.ops K).Realizes p N →
      StarStage.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n} L p N →
      HasStarTests.{u,g,max g r,i,o,t,v,k,a} (L.ops K) p N ∧
      (∀ S : (L.ops K).Splitting p N, ((L.table K).packet x).MultiplicityFree →
        (L.ops K).Distinguished p N S)

end Langlands.Endoscopy.CoTempered
