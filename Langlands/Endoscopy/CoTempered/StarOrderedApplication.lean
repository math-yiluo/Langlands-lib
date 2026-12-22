import Langlands.Endoscopy.CoTempered.StarBoundedDistinguished
import Langlands.Endoscopy.CoTempered.StarBoundedInputs
import Langlands.Endoscopy.CoTempered.StarBoundedFamily
import Langlands.Endoscopy.CoTempered.StarJacquetTable
import Langlands.Endoscopy.CoTempered.StarFieldTests
import Langlands.Endoscopy.CoTempered.OrderedSwap

/-! # Scalar action from ordered transfer and the packet induction steps -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates GenericIntertwining
open scoped Classical
open PacketTable.Transfers Tempered
universe u g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂ f b d₁ j m n

set_option maxHeartbeats 4000000

/-- Implications for the restriction, ordered and opposite inductions, and
application of the marked diagram. -/
structure StarOrderedLemmas : Prop where
  bound : StarBoundedStatement.{t,v,k,i,g,max g r,o,a}
  action : StarBoundedDistinguishedStatement.{t,v,k,i,g,max g r,o,a}
  restrict : StarBoundedInputsStatement.{t,v,k,i,g,max g r,o,a}
  family : StarBoundedFamilyStatement.{g,max g r,i,o,t,v,k,s}
  order : OrderedAubertStatement.{t,v,k,i,g,max g r,o,a,s}
  image : OrderedImageStatement.{t,v,k,i,g,max g r,o,a}
  lifting : OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a}
  transfer : OrderedSwapStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,m,n}
  field : StarFieldTestLemmas.{u,g,r,i,o,w,t,v,k,a,l,e₁,h}
  tests : StarFieldTestsStatement.{u,g,r,i,o,w,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁}
  assembly : SwapAssemblyStatement.{u,t,v,k,i,g,r,o,a,s,z₃,b₁,v₁,v₂}
  geometry : SwapAssemblyLemmas.{u,t,v,k,i,g,r,o,a,s,z₃,b₁,v₁,v₂}

/-- Consequences available before scalar induction, on the same assignment
used to form the presentation and the two normalized operators. -/
structure StarOrderedInputs {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} (L.table G.extension) G.degree) : Prop where
  packet : L.PacketInput G
  tempered : L.TemperedInput G
  pairings : StarTablePairings L G
  assigned : U.Assigned
  top : ∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)
  residual : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    p.residual.G.CoTempered p.residual.ψ ∧
    ∀ s, Generic.ProductECR (L.table G.extension) ((L.table G.extension).packet p.residual)
      ((L.transfer G.extension).E p.residual s)
  normalization : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    Normalized (L.ops G.extension) p ∧ ResidualScalars (L.ops G.extension) p
  free : ∀ (x : Key G.extension), InRange G x → ((L.table G.extension).packet x).MultiplicityFree
  dual : ∀ (x : Key G.extension) (hx : InRange G x),
    DualInduction (U.source x hx.bound hx.2) U.J (L.ops G.extension)

/-- Apply scalar induction to each marked occurrence and return both the
distinguished and the full scalar action on the original system. -/
def StarOrderedApplicationStatement : Prop :=
  StarOrderedLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂,f,b,d₁,j,m,n} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.TemperedInput G → StarTablePairings L G →
    (L.table G.extension).TrivialEndpoint →
    StandardRange (L.table G.extension) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
      (C₀ : PacketCoordinates (L.table G.extension)), U.Assigned → U.Star → U.Virtual →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let C := StarBounded.coordinates G.degree C₀
    ∀ (M : (R.table G.extension).Models) (I : OrderedSwap.Reflections (R.table G.extension)),
    OrderedSwap.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,m,n} R G U' F M I →
    ∀ (Y : C.Charts (R.ops G.extension) G), ChartAnalysis.{t,v,k,i,g,max g r,o,a,b₁,v₁,v₂} Y →
    (StarOrderedInputs R G U' → Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t}
      (R.ops G.extension) S W (starScope R G (F.domain (R.ops G.extension))))) →
    (StarOrderedInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarOneDiagram.{u,g,r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N) →
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
