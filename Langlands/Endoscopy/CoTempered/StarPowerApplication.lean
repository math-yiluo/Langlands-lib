import Langlands.Endoscopy.CoTempered.StarOrderedApplication
import Langlands.Endoscopy.CoTempered.StarPowerSteps
import Langlands.Endoscopy.CoTempered.StarOddRestriction
import Langlands.Endoscopy.CoTempered.OrderedNormalization

/-! # The distinguished and full scalar actions from bounded packet powers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered GenericIntertwining
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open PacketTable.Transfers NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open ECR Packet.BlockProjection Langlands.VirtualRepresentation.Weil
open scoped Classical

set_option maxHeartbeats 5000000

namespace OrderedSwap
universe u t v k i g r o a l f b d₁ s z₃ j m n z₅
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

/-- The parabolic inputs on both sides of the swap use the unpaired
realizations and the twisted Levi identities in the common field. -/
structure ChartData (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (M : (L.table G.extension).Models) (I : Reflections (L.table G.extension)) : Prop where
  duality : U.J = (L.table G.extension).duality M
  rows : ∀ x h co, PacketTable.AubertFamily.OrderedData (L.transfer G.extension) A.M M
    (U.source x h co).swap
  fibers : ∀ (x : Key G.extension), x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
    ∀ h, Fibers.{t,v,k,i,g,r,o,m,n} I x h
  terminal : ∀ x h co (ho : Outer (L.table G.extension) x),
    let X := (U.source x h co).swap
    ∀ (d : (L.table G.extension).S.DetTwist ((L.table G.extension).P X.original).group)
      (b c : X.old.Occ), ((L.table G.extension).packet X.original).label c =
        d.twist (((L.table G.extension).packet X.original).label b) →
      TerminalDeterminant.Pair.{g,r,j} (I x ho) (M ((L.table G.extension).P x).group)
        (X.old.label b) (X.old.label c)
  operators : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    Nonempty (OrderedNormalization.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} A (L.ops G.extension) p)
  pairs : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (co : p.residual.G.CoTempered p.residual.ψ),
    let X := U.source x hx.bound hx.2
    let Y := U.source p.residual ((residualBound p).trans hx.bound) co
    ∀ (q : (L.table G.extension).Presentation X.swap.original) (ht : q.t = p.t)
      (h : q.residual = Y.swap.original),
      (∀ j, A.M.Swapped (p.gl (Fin.cast ht j)) (q.gl j)) →
      MatchedInductions.{t,v,k,i,g,r,o,a,s,z₃} X U.J p Y q (L.ops G.extension) h ∧
      (p.t = 1 → Nonempty (OrderedNormalization.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} A (L.ops G.extension) q))

end OrderedSwap

section
universe t v k i g r o w u z₄
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} [DecidableEq W] {F : StarFactors.{u}}

/-- The geometric inputs for the positive powers, with one-pair laws at
vanishing odd powers in the family of the source. -/
structure StarSegmentGeometry (D : TableJacquetData B E W) (N : ℕ)
    (L : TableLabels B W) (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) where
  tower : D.Tower
  finite : ∀ H m H' P, D.levi H m H' = some P → P.FiniteSeries
  nonzero : ∀ ρ d, Nontrivial (D.seg ρ d)
  rank : ∀ ρ, D.rank ρ = (basis ρ).1.val
  signs : D.Signs
  regular : ∀ x : Key K, x.G.degree ≤ N → x.G.Tempered x.ψ →
    B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular
  action : ∀ x : Key K, x.G.degree ≤ N → x.G.Tempered x.ψ → B.EvenAction x
  lower : ∀ σ : TableOcc B, ∀ ρ d, 2 ≤ d → (ρ,d) ∈ σ.param L →
    ∃ y : Key K, y.G.Tempered y.ψ ∧ (B.P y).bad = 0 ∧ σ.key.G.SameFamily y.G ∧
      Finset.univ.val.map (L.label y) = lowerBlocks ρ d (σ.param L)
  diagrams : ∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
    2 ≤ d → (ρ,d) ∈ σ.param L → ∀ C : TableShortening L σ ρ d, σ.key.G.SameFamily C.key.G →
    ∃ Z : Set (Spectrum.ScalarDatum.{t,v,k,i,g,max g (r+1),o} B.S),
      Spectrum.ScalarDatum.Recursion Z ∧ ∀ x, ∃ n ∈ Z, ∃ m ∈ Z,
        Nonempty (Spectrum.JacquetDiagram.{t,v,k,i,g,max g (r+1),o,z₄,i} B.S
          (B.packet σ.key) (B.packet C.key) (C.matrix jac)
          (Finset.univ.filter fun j => C.row.label j = (ρ,d)) x (project C.row.f x) n m)
  pairs : ∀ jac, D.Actual jac → ∀ code, ∀ (σ : TableOcc B) b d,
    2 ≤ d → Odd ((σ.param L).count (b,d)) →
    (tableSpectrum B L code jac).power b d σ ((σ.param L).count (b,d)) = 0 →
    Nonempty (InitialBounded.Segment (starFamilySpectrum L code jac σ) b d)

end

universe u g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂ f b d₁ j m n q f₁ q₁ j₂ z₁ s₂ s₃ h₀ j₀ p₀ z₀ z₄ z₅

/-- The common row and the four case inputs using only one-pair laws
for the construction of the odd predecessor. -/
def StarSegmentModels {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W] : Prop :=
  ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels (L := L) (G := G) (A := A) c,
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∃ J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W,
      Nonempty (StarSegmentGeometry.{t,v,k,i,g,max g r,o,w,u,z₄} (F := c.X.D.factors)
        J G.degree Z.M c.blocks.basis) ∧
      ∀ H : StarPowerRow (L := L) (G := G) (A := A) c U Z, J.Actual H.T.jac →
      ∃ P : c.X.Parabolics,
        (c.X.Almost P → Nonempty (StarPowerInitial.{u,g,r,i,o,w,t,v,k,a,l,s,h₀,j₀,p₀,z₀} H P)) ∧
        (¬ c.X.Almost P → Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)) ∧
        JacquetRecursion.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} L (G := G) c P H.T H.D ∧
        (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
          StarPacketMixed (L.ops G.extension) c.X)

/-- Apply the induction to the ordered scalar problem on the original
system. The analytic inputs concern the actual single marked summands. -/
def StarPowerApplicationStatement : Prop :=
  StarOrderedApplicationStatement.{u,g,r,i,o,w,t,v,k,a,l,s,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂,f,b,d₁,j,m,n} →
  StarOrderedLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂,f,b,d₁,j,m,n} →
  OrderedNormalizationStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅} →
  OrderedOrbitalStatement.{g,u} → Transfer.MatchingStatement.{u} →
  StarOddRestrictionStatement.{u,g,max g r,i,o,w,t,v,k} →
  TableSeparationStatement.{u,g,max g r,i,o,w,t,v,k} →
  StarPowerStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁,s₂,s₃,h₀,j₀,p₀,z₀,z₄} →
  StarJointLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁} →
  StarPowerRowStatement.{u,g,r,i,o,w,t,v,k,a,l,s} →
  StarPowerTableStatement.{t,v,k,i,g,max g r,o,a,w,u,z₄} →
  StarPowerLemmas.{t,v,k,i,g,max g r,o,a,w,u} →
  InitialBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h₀,j₀,p₀,z₀} →
  InitialMVWStatement.{g,max g r,i,o,w,t,v,k,l} →
  InitialMovesStatement.{g,r,i,o,w,t,v,k,l,u} →
  InitialPackingStatement.{g,r,i,o,w,t,v,k,l} →
  InitialBoundedStatement.{w,t,v,k,i,g,max g r,o,h₀,j₀,p₀} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.TemperedInput G → StarTablePairings L G →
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
    (StarOrderedInputs R G U' →
      StarSegmentModels.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,h₀,j₀,p₀,z₀,z₄} R G F U' W) →
    (StarOrderedInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarOneDiagram.{u,g,r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N) →
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
