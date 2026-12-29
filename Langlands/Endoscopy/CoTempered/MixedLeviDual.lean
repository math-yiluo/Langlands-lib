import Langlands.Endoscopy.CoTempered.StarTableEmbedding
import Langlands.Endoscopy.ECR.MVWQuotient
import Langlands.Representation.Induction.SmoothModuleTransport
import Langlands.Group.GL.LocalFieldTopology

/-! # Twisted smooth duality for a listed classical induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet Aubert.General GeneralLinear
open ClosedSemidirect MeasureTheory
open scoped NNReal
universe t v k i g r o u
set_option maxHeartbeats 1800000
namespace MixedLeviDual

/-- The automorphism stabilizes the parabolic and its radical, acting
factorwise after projection. The modulus uses the same Haar normalization as
the normalized induction functor. -/
structure Geometry {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H G : B.C.G} {n : ℕ} (L : TableLevi B E H G n)
    (θ : (B.Y.group H).X ≃ₜ* (B.Y.group H).X)
    (α : GeneralLinear n E ≃ₜ* GeneralLinear n E)
    (β : (B.Y.group G).X ≃ₜ* (B.Y.group G).X) : Prop where
  unimodular : ∀ x : (B.Y.group H).X, Measure.modularCharacter x = 1
  closed : IsClosed (L.P : Set (B.Y.group H).X)
  continuous : Continuous L.decomp.projection
  compact : CompactSpace (Induction.LeftQuotient L.P)
  modulus : letI : LocallyCompactSpace L.P := closed.locallyCompactSpace
    ∀ p : L.P, Measure.modularCharacter p =
      (HaarModulus.closedRestrictCharacter L.U L.closed L.P L.decomp.le_normalizer p : ℝ≥0)
  radical : ∀ x, x ∈ L.U ↔ θ x ∈ L.U
  parabolic : ∀ x, x ∈ L.P ↔ θ x ∈ L.P
  factors : let a := L.equiv.toMonoidHom.comp L.decomp.projection
    ∀ x : L.P, a (transportSubgroupEquiv θ parabolic x) = (α (a x).1, β (a x).2)

/-- Exchange on the general linear factor alone, using the topology of `T`. -/
def LinearExchange {E : Type u} [Field E] (T : LocalFieldData E) {n : ℕ}
    (α : letI := T.topology; GeneralLinear n E ≃ₜ* GeneralLinear n E)
    (Y X : letI := T.topology; SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  Nonempty (Representation.Equiv ((smoothContragredient Y.representation).comp α.toMonoidHom)
    X.representation)
end MixedLeviDual

/-- Exchange the two linear factors of opposite exponent in a standard
module comparison by taking the twisted dual of normalized induction. -/
def MixedLeviDualStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {H G : B.C.G} {n : ℕ} (L : TableLevi B E H G n)
      (θ : (B.Y.group H).X ≃ₜ* (B.Y.group H).X)
      (α : GeneralLinear n E ≃ₜ* GeneralLinear n E)
      (β : (B.Y.group G).X ≃ₜ* (B.Y.group G).X)
      (Y X : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E))
      (τ : B.S.Irr G),
      MixedLeviDual.Geometry L θ α β →
      IsAdmissible Y.representation →
      MixedLeviDual.LinearExchange T α Y X →
      Nonempty ((twistedDual β ((B.Y.group G).model τ)).Equiv
        ((B.Y.group G).model τ).representation) →
      Nonempty ((twistedDual θ (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} L Y
        ((B.Y.group G).model τ))).Equiv (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u}
          L X ((B.Y.group G).model τ)).representation)

#check MixedLeviDualStatement
end Langlands.Endoscopy.CoTempered
