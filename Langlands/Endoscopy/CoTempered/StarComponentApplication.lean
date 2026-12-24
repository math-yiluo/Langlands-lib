import Langlands.Endoscopy.CoTempered.StarPowerApplication
import Langlands.Endoscopy.CoTempered.StarComponentInputs
import Langlands.Endoscopy.CoTempered.StarComponentPower
import Langlands.Endoscopy.CoTempered.ComponentScalarReduction
import Langlands.Endoscopy.CoTempered.ComponentSwapGeometry
import Langlands.Endoscopy.CoTempered.ComponentSwapAssembly
import Langlands.Endoscopy.CoTempered.ComponentOrderedSwap

/-! # Applying the scalar induction with the component packet theorem -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered GenericIntertwining
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open PacketTable.Transfers NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open ECR Packet.BlockProjection Langlands.VirtualRepresentation.Weil
open scoped Classical

set_option maxHeartbeats 5000000
universe u g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂ f b d₁ j m n q f₁ q₁ j₂ z₁ s₂ s₃ h₀ j₀ p₀ z₀ z₄ z₅

/-- Implications for the restriction, ordered and opposite inductions, and
application of the marked diagram. -/
structure StarComponentLemmas : Prop where
  bound : StarBoundedStatement.{t,v,k,i,g,max g r,o,a}
  action : StarBoundedDistinguishedStatement.{t,v,k,i,g,max g r,o,a}
  restrict : StarComponentInputsStatement.{t,v,k,i,g,max g r,o,a}
  family : StarBoundedFamilyStatement.{g,max g r,i,o,t,v,k,s}
  order : OrderedAubertStatement.{t,v,k,i,g,max g r,o,a,s}
  image : OrderedImageStatement.{t,v,k,i,g,max g r,o,a}
  lifting : OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a}
  transfer : ComponentOrderedSwapStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,m,n}
  field : StarFieldTestLemmas.{u,g,r,i,o,w,t,v,k,a,l,e₁,h}
  tests : StarFieldTestsStatement.{u,g,r,i,o,w,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁}
  assembly : ComponentSwapAssemblyStatement.{u,t,v,k,i,g,r,o,a,s,z₃,b₁,v₁,v₂}
  geometry : ComponentSwapAssemblyLemmas.{u,t,v,k,i,g,r,o,a,s,z₃,b₁,v₁,v₂}
  row : ComponentSwapGeometryStatement.{t,v,k,i,g,max g r,o,a,s,z₃,u}
  reduction : ComponentScalarReductionStatement.{t,v,k,i,g,max g r,o,a,s,z₃,i,u,o,i,max g ((max g r)+1)}

/-- Apply the induction to the ordered scalar problem on the original
system. The analytic inputs concern the actual single marked summands. -/
def StarComponentApplicationStatement : Prop :=
  StarComponentLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂,f,b,d₁,j,m,n} →
  OrderedNormalizationStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} →
  OrderedOrbitalStatement.{g,u} → Transfer.MatchingStatement.{u} →
  StarOddRestrictionStatement.{u,g,max g r,i,o,w,t,v,k} →
  TableSeparationStatement.{u,g,max g r,i,o,w,t,v,k} →
  StarComponentPowerStatement.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁,s₂,s₃,h₀,j₀,p₀,z₀,z₄} →
  StarJointLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁} →
  StarPowerLemmas.{t,v,k,i,g,max g r,o,a,w,u} →
  InitialBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h₀,j₀,p₀,z₀} →
  InitialMVWStatement.{g,max g r,i,o,w,t,v,k,l} →
  InitialMovesStatement.{g,r,i,o,w,t,v,k,l,u} →
  InitialPackingStatement.{g,r,i,o,w,t,v,k,l} →
  InitialBoundedStatement.{w,t,v,k,i,g,max g r,o,h₀,j₀,p₀} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.ComponentTemperedInput G → StarTablePairings L G →
    (L.table G.extension).TrivialEndpoint →
    StandardRange (L.table G.extension) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
      (rows : StarRowModels (L := L) (G := G) U A), U.Star → U.Virtual →
    StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let C := StarBounded.coordinates G.degree rows.coordinates
    ∀ (M : (R.table G.extension).Models) (I : OrderedSwap.Reflections (R.table G.extension)),
    OrderedSwap.ChartData.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,m,n,z₅} R G U' F M I →
    ∀ (Y : C.Charts (R.ops G.extension) G), ChartAnalysis.{t,v,k,i,g,max g r,o,a,b₁,v₁,v₂} Y →
    (StarComponentInputs R G U' →
      StarSegmentModels.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,h₀,j₀,p₀,z₀,z₄} R G F U' W) →
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarOneDiagram.{u,g,r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N) →
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
