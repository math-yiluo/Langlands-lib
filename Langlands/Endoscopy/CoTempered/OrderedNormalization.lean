import Langlands.Endoscopy.CoTempered.OrderedConjugation
import Langlands.Endoscopy.CoTempered.OrderedRational
import Langlands.Endoscopy.CoTempered.OrderedSwap
import Langlands.LocalField.Canonical

/-! # The unshifted Levi identity on the original packet operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketTable.Transfers HarmonicAnalysis
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open OrderedProduct OrderedResidual LeviIndex MeasureTheory Induction.BinaryTensor
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u t v k i g r o a l f b d z

namespace OrderedNormalization

/-- An occurrence family with coefficients including any subgroup index. -/
structure Family (H : LocalGroup.{g}) where
  J : Type o
  [finite : Fintype J]
  label : J → H.Irr.{g,r}
  weight : J → ℂ

attribute [instance] Family.finite

namespace Family
variable {H P N : LocalGroup.{g}}

def stable (A : Family.{g,r,o} H) : Distribution H.X :=
  ∑ j, A.weight j • H.theta (A.label j)

/-- Character of an actual three-factor external tensor representation. -/
def character [SecondCountableTopology H.X] [SecondCountableTopology P.X]
    [SecondCountableTopology N.X] (x : H.Irr.{g,r}) (y : P.Irr.{g,r}) (z : N.Irr.{g,r}) :
    Distribution (H.X × P.X × N.X) :=
  Character.distribution (H.haar.prod (P.haar.prod N.haar))
    (external (H.model x).representation (external (P.model y).representation (N.model z).representation))
    (TwoFactorExternalTensor.admissible _ _ x.property
      (TwoFactorExternalTensor.admissible _ _ y.property z.property))

def full [SecondCountableTopology H.X] [SecondCountableTopology P.X]
    [SecondCountableTopology N.X] (A : Family.{g,r,o} H) (B : Family.{g,r,o} P)
    (C : Family.{g,r,o} N) : Distribution (H.X × P.X × N.X) :=
  ∑ j, A.weight j • ∑ k, B.weight k • ∑ l, C.weight l •
    character (A.label j) (B.label k) (C.label l)

end Family

variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

def ofPacket (B : PacketTable.{t,v,k,i,g,max g r,o} K) (P : ECR.Parameter.{t,v,k,i} B.C)
    (L : B.S.PacketAt.{t,v,k,i,g,max g (max g r+1),o} P) :
    Family.{g,max g r,o} (B.Y.group P.group) where
  J := L.Occ
  label := L.label
  weight j := (↑(B.pointIndex P.group) : ℂ)⁻¹ * L.pairing j (P.family.centralRelations.mkQ (0 + P.sArthur))

section
variable {U : R.linear.Twists p} {w : p.Weyl} {s : A (B.P p.residual).I}
    {Y : D.OrderedCuts p.residual s} {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {X : SourceSpace F}
    {V : StableSpace F} {m : LocalMatching X V}

/-- The original twisted endoscopic normalization tested in multiplicative,
measure-preserving coordinates conjugating the lift to the cycle twist. -/
def Identity (Q : R.LeviFactors p) (C : ProductChart Y m)
    (T : LeviCycles.Blocks.{t,v,k,i,g,max g r,o,d,g} U w) : Prop :=
  letI := Q.countGL
  let A := ofPacket B _ (D.E p.residual s).posPacket
  let Z := ofPacket B _ (D.E p.residual s).negPacket
  ∃ (_ : SecondCountableTopology T.H.X)
    (_ : SecondCountableTopology (B.Y.group (D.E p.residual s).split.pos.param.group).X)
    (_ : SecondCountableTopology (B.Y.group (D.E p.residual s).split.neg.param.group).X)
    (L : Family.{g,max g r,o} T.H), T.stable = L.stable ∧
    ∀ e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p, Reads (R := R) T e →
      (∀ y z, e (y * z) = e y * e z) →
      MeasurePreserving e (Measure.pi fun j => (T.X j).haar) (R.linear.glGroup p).haar →
      (∀ z h, (R.lift p w).act (e z, h) = (e (fun j => T.η j (z j)), h)) →
      ∀ φ h, Supported D p.residual s T.H h → ∀ u v, Slices (R := R) T C e φ h u v →
        (∀ δ, ∃ f g, RawTests T m δ u v f g ∧
          ∀ γ, ratio D p.residual s * T.O.productSum γ f = T.E.productSum γ g) →
        pointTrace Q w s φ = L.full A Z h

end

variable {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

set_option maxHeartbeats 2600000 in
/-- One common field and one residual chart per component. The choice of
cycle blocks may depend on the descent and signed Weyl element. -/
structure Data (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)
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
  involution : ∀ j, Function.Involutive (θ (p.gl j))
  lift : ∀ w m, (R.lift p w).act m =
    (fun j => SignedTensor.entry (fun b => ⇑(θ b)) (SignedTensor.source w.preserves j)
      (w.flip j) (m.1 (w.perm.symm j)), m.2)
  Y : ∀ s, D.OrderedCuts p.residual s
  chart : let H := A.P.F.canonicalTopologicalData
          letI := H.topology
          letI := H.valuativeRel
          letI := H.localField
          ∀ s, (Y s).GridSpan ∧ ∃ (X : SourceSpace A.P.F.Carrier) (V : StableSpace A.P.F.Carrier)
            (m : LocalMatching X V) (C : ProductChart (Y s) m),
            Nonempty (LocalMatching.LocalSolutions.{u,z} m) ∧
            ∀ U, R.linear.Descends p θ T U → ∀ w cycles, Cycles w cycles →
              ∃ T' : LeviCycles.Blocks.{t,v,k,i,g,max g r,o,d,g} U w,
                T'.C = cycles ∧ Identity Q C T'

end OrderedNormalization

set_option maxHeartbeats 2400000 in
/-- Evaluate the full target character and specialize the twisted Levi
identity to the ordered parabolic used on either side of the swap. -/
def OrderedNormalizationStatement : Prop :=
  (∀ {H P N : LocalGroup.{g}} [SecondCountableTopology H.X] [SecondCountableTopology P.X]
    [SecondCountableTopology N.X] (A : OrderedNormalization.Family.{g,max g r,o} H)
    (B : OrderedNormalization.Family.{g,max g r,o} P) (C : OrderedNormalization.Family.{g,max g r,o} N),
    A.full B C = Distribution.tensor A.stable (Distribution.tensor B.stable C.stable)) ∧
  (OrderedOrbitalStatement.{g,u} → Transfer.MatchingStatement.{u} →
    ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
      {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}},
      B.TrivialEndpoint → ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S) (R : D.Operators) {x : Key K}
      (p : B.Presentation x), OrderedNormalization.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p →
      ∀ I : OrderedSwap.Reflections B, Nonempty (OrderedSwap.Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A R p))

end Langlands.Endoscopy.CoTempered
