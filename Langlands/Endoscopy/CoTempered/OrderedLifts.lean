import Langlands.Endoscopy.CoTempered.OrderedExtension

/-! # The ordered normalization from representatives on Levi factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketTable.Transfers HarmonicAnalysis
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open OrderedProduct OrderedResidual OrderedCycles Tempered
open scoped Classical
universe u t v k i g r o a l f b d z

namespace OrderedLifts
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    (θ : ∀ b, MulAut (R.linear.points b))

/-- The signed permutation in Levi coordinates, with the flip at the destination. -/
def signed (w : p.Weyl) (m : R.linear.Levi p) : R.linear.Levi p :=
  (fun j => SignedTensor.entry (fun b => ⇑(θ b)) (SignedTensor.source w.preserves j)
    (w.flip j) (m.1 (w.perm.symm j)), m.2)

/-- The ambient image of a Levi point. -/
abbrev embed (m : R.linear.Levi p) : (B.group x).X := (R.model p).lift m

/-- The product discrepancy centralizes the Levi. For each generating
representative test conjugation on just one factor at a time. -/
structure Generators : Prop where
  defect : ∀ (v w : p.Weyl) m, Commute
    ((R.lift p (v * w)).rep⁻¹ * ((R.lift p v).rep * (R.lift p w).rep)) (embed R p m)
  factors : ∀ w : p.Weyl, ((∃ σ, w = (p.permGen σ).2) ∨ (∃ j, w = (p.reflGen j).2)) →
    (∀ j y, (R.lift p w).rep * embed R p (Pi.mulSingle j y, 1) =
      embed R p (signed R p θ w (Pi.mulSingle j y, 1)) * (R.lift p w).rep) ∧
    ∀ h, Commute (R.lift p w).rep (embed R p (1,h))

variable {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

set_option maxHeartbeats 2800000 in
/-- Use the same residual cuts for all signed permutations and one
normalization on full matching tests per cycle decomposition. -/
structure Realization (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)
    (R : D.Operators) {x : Key K} (p : B.Presentation x) where
  unpaired : ∃ na : NonarchimedeanGroup (B.group x).X,
    letI := na
    ∀ c : p.Class, ∃ (Z : R.GenericRealization p c)
      (H : ArthurOperatorData.{g,max g r,u,f,b,0} (Z.model.rep (R.linear.inducing p c))
        Z.lift Z.scalar Z.family),
      HEq H.lifts.F A.P.F ∧ HEq H.lifts.E (baseExtension A.P.F) ∧ HEq H.lifts.ψ A.ψF
  θ : ∀ b, MulAut (R.linear.points b)
  T : R.linear.Sources p θ
  Q : R.LeviFactors p
  generators : Generators R p θ
  Y : ∀ s, D.OrderedCuts p.residual s
  chart : let H := A.P.F.canonicalTopologicalData
          letI := H.topology
          letI := H.valuativeRel
          letI := H.localField
          ∀ s, (Y s).GridSpan ∧ ∃ (X : SourceSpace A.P.F.Carrier) (V : StableSpace A.P.F.Carrier)
            (m : LocalMatching X V) (C : ProductChart (Y s) m),
            Nonempty (LocalMatching.LocalSolutions.{u,z} m) ∧
            ∀ w c (hc : Cycles w c), ∃ J : Row.{t,v,k,i,g,r,o,a,d} R T c,
              OrderedExtension.Normalized Q C hc J

end OrderedLifts

open OrderedLifts

set_option maxHeartbeats 2800000 in
/-- The generator criterion recovers the signed action on every word.
In the packet range it gives the ordered normalization for the same
operators, cuts and standard sources. -/
def OrderedLiftsStatement : Prop :=
  (∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (θ : ∀ b, MulAut (R.linear.points b)),
    Generators R p θ ↔ (∀ j, Function.Involutive (θ (p.gl j))) ∧
      ∀ w m, (R.lift p w).act m = signed R p θ w m) ∧
  (OrderedOrbitalStatement.{g,u} → Transfer.OrbitalStatement.{u} → Transfer.MatchingStatement.{u} →
    ∀ {W : Type t} [Group W] [TopologicalSpace W] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} W)
      (G : Index (Quadratic W)), L.PacketInput G →
      ∀ {K : Option (Quadratic W)} {x : Key K}, x.G.degree ≤ G.degree →
      ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
        (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table K) S)
        (R : (L.transfer K).Operators) (p : (L.table K).Presentation x),
        ∀ J : Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p,
          ∃ N : OrderedNormalization.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p,
            N.Q = J.Q ∧ N.Y = J.Y ∧ N.θ = J.θ ∧ HEq N.T J.T)

end Langlands.Endoscopy.CoTempered
