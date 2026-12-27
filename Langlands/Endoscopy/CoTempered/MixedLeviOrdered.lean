import Langlands.Endoscopy.CoTempered.MixedLeviProduct
import Langlands.Endoscopy.CoTempered.OrderedLifts
import Langlands.Endoscopy.CoTempered.LeviEndpoint

/-! # Ordered lifts for mixed residual packets -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits OrderedSwap
universe u t v k i g r o a l f b d z
set_option maxHeartbeats 3800000

namespace MixedLeviOrdered

/-- The ordered transfer arguments up to the orbital formulas, followed
by comparison for general residual packets and the split endpoint. -/
structure Lemmas : Prop where
  lifts : OrderedLiftsStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z}
  orbital : OrderedOrbitalStatement.{g,u}
  transfer : Transfer.OrbitalStatement.{u}
  matching : Transfer.MatchingStatement.{u}
  normalization : OrderedNormalizationStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z}
  image : OrderedImageStatement.{t,v,k,i,g,max g r,o,a}
  lifting : OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a}
  product : MixedLeviProductStatement.{t,v,k,i,g,max g r,o,a}
  endpoint : LeviEndpointStatement.{t,v,k,i,g,max g r,o,a,d,g}

end MixedLeviOrdered

/-- Signed data for a presentation whose residual key lies strictly below
the ambient degree. The determinant action is only used on a nontrivial
even orthogonal residual group. -/
def MixedLeviOrderedStatement : Prop :=
  MixedLeviOrdered.Lemmas.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} W)
    (G : Index (Quadratic W)), L.PacketInput G →
    ∀ {K : Option (Quadratic W)} {x : Key K}, x.G.degree ≤ G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table K) S)
      (p : (L.table K).Presentation x), p.residual.G.degree < G.degree →
      (L.table K).TrivialEndpoint → Reflections (L.table K) →
      (Outer (L.table K) p.residual → ∃ τ : (L.table K).S.DetTwist ((L.table K).P p.residual).group,
        Nonempty ((L.table K).Action p.residual τ)) →
      OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A (L.ops K) p → SignedData (L.ops K) p

#check MixedLeviOrderedStatement
end Langlands.Endoscopy.CoTempered
