import Langlands.Endoscopy.CoTempered.OrderedMatching
import Langlands.Endoscopy.CoTempered.OrderedCycles

/-! # The defining normalization of the extension on the full Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers HarmonicAnalysis
open SimultaneousTransfer LocalGroup.OrderedOrbits OrderedProduct OrderedResidual LeviIndex
open OrderedNormalization OrderedCycles Tempered
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u t v k i g r o a d

namespace OrderedExtension
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {θ : ∀ b, MulAut (R.linear.points b)} {P : R.linear.Sources p θ}
    {w : p.Weyl} {c : CycleCoordinates (Fin p.t)}

set_option maxHeartbeats 2700000 in
/-- Normalize the original extension against the full rational matching
relation for one choice of product family. Compare the quotient integrands
for one choice of cycle coordinates and residual representatives. -/
def Normalized {s : A (B.P p.residual).I} {Y : D.OrderedCuts p.residual s}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}
    (Q : R.LeviFactors p) (C : ProductChart Y m) (hc : Cycles w c)
    (T : Row.{t,v,k,i,g,r,o,a,d} R P c) : Prop :=
  letI := Q.countGL
  let A := ofPacket B _ (D.E p.residual s).posPacket
  let Z := ofPacket B _ (D.E p.residual s).negPacket
  ∃ (_ : SecondCountableTopology (B.Y.group (D.E p.residual s).split.pos.param.group).X)
    (_ : SecondCountableTopology (B.Y.group (D.E p.residual s).split.neg.param.group).X)
    (X' : SourceSpace F) (V' : StableSpace F) (n : LocalMatching X' V')
    (source : SchwartzBruhat (R.linear.Levi p) → X'.tests.Test)
    (target : SchwartzBruhat (T.H.X × LeviCycles.Pair D p.residual s) → V'.tests.Test)
    (L : Family.{g,max g r,o} T.H),
    letI := T.β.toHomeomorph.secondCountableTopology
    Realizes T.β T.F L ∧
    (∀ φ h, Supported D p.residual s T.H h → Transfer.Matches n.A (source φ) (target h) →
      pointTrace Q w s φ = L.full A Z h) ∧
    ∃ e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p,
      (∀ z j l, e z (c.pos ⟨j,l⟩) = SignedTensor.entry (fun b => ⇑(θ b)) (hc.label j l).symm
        (c.change j l) (T.α j (z j) l)) ∧
      ∀ φ h, Supported D p.residual s T.H h →
      ∃ (u : (∀ j, (T.X j).X) → X.tests.Test) (v : (∀ j, (T.Y j).X) → V.tests.Test),
        (∀ z, C.classes.SourceTest (SchwartzBruhat.sliceSnd φ (e z)) (u z)) ∧
        (∀ z, C.classes.TargetTest (toKeys D p.residual s (SchwartzBruhat.sliceSnd h (T.β.symm z)))
          (v z)) ∧
        OrderedMatching.Charts m n T.O T.E u v (source φ) (target h) (ratio D p.residual s)

end OrderedExtension

set_option maxHeartbeats 2100000 in
/-- Realizations give the same three-factor character. The full matching
normalization implies the trace comparison for all admissible slice choices. -/
def OrderedExtensionStatement : Prop :=
  (∀ {ι : Type} [Fintype ι] {Y : ι → LocalGroup.{g}} {H P N : LocalGroup.{g}}
    [SecondCountableTopology H.X] [SecondCountableTopology P.X] [SecondCountableTopology N.X]
    (β : H.X ≃ₜ* (∀ j, (Y j).X)) (F : ∀ j, Family.{g,r,o} (Y j))
    (L M : Family.{g,r,o} H), Realizes β F L → Realizes β F M →
      ∀ (A : Family.{g,r,o} P) (Z : Family.{g,r,o} N), L.full A Z = M.full A Z) ∧
  (OrderedOrbitalStatement.{g,u} → Transfer.OrbitalStatement.{u} → Transfer.MatchingStatement.{u} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {θ : ∀ b, MulAut (R.linear.points b)} {P : R.linear.Sources p θ}
    {w : p.Weyl} {c : CycleCoordinates (Fin p.t)}
    {s : A (B.P p.residual).I} {Y : D.OrderedCuts p.residual s}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}
    (Q : R.LeviFactors p) (C : ProductChart Y m) (hc : Cycles w c)
    (T : Row.{t,v,k,i,g,r,o,a,d} R P c),
    OrderedExtension.Normalized Q C hc T → Equation Q C hc T)

end Langlands.Endoscopy.CoTempered
