import Langlands.Endoscopy.Tempered.MixedBlockChartStatement
import Langlands.Endoscopy.CoTempered.OrderedExtension

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open HarmonicAnalysis MeasureTheory MixedLevi CoTempered SimultaneousTransfer
open OrderedResidual OrderedNormalization LocalGroup.OrderedOrbits
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u v w i g r o a q b z

set_option maxHeartbeats 3100000 in
/-- The rational matching normalization at the original representative
supplies the point character identity in mixed GL cycle coordinates. -/
def MixedRationalStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {x : Key K} {p : B.ProperInduction x} {L : B.GeneralLinear}
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    {P : ParabolicModel (B.group x).X (p.Levi L)} {w : P.Lift}
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    {s : A (B.P p.residual).I} {Y : D.OrderedCuts p.residual s}
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V} (C : ProductChart Y m),
    Nonempty (LocalMatching.LocalSolutions.{b,z} m) → Y.GridSpan →
    Geometry Y ∧
    ∀ {c : ℕ} (Z : Fin c → LocalGroup.{g}) [∀ j, SecondCountableTopology (Z j).X]
      (σ : ∀ j, (Z j).X →* (Z j).X) (l : Fin c → ℕ)
      (η : ∀ j, (Fin (l j + 1) → (Z j).X) →* (Fin (l j + 1) → (Z j).X))
      (Single : ∀ j, SchwartzBruhat (Z j).X → ℂ → Prop)
      (α : p.GLProduct L ≃ₜ* (∀ j, Fin (l j + 1) → (Z j).X)),
    (∀ j, Continuous (η j)) →
    let A : Fin c → LocalGroup.{g} := fun j =>
      { X := Fin (l j + 1) → (Z j).X, haar := Measure.pi (fun _ => (Z j).haar), identity := ⊤ }
    ∀ (R : Fin c → LocalGroup.{g}) [∀ j, SecondCountableTopology (R j).X]
      {Γ : Fin c → Type g} (O : LeviOrbitFamily.{0,g,q,g} Γ (fun j => (A j).haar) η)
      (E : LeviOrbitFamily.{0,g,q,g} Γ (fun j => (R j).haar) (fun j => MonoidHom.id (R j).X))
      (J : ∀ j, Family.{g,max g r,o} (R j)),
    (∀ j, HasSingleTransfer O E j (Z j).haar (σ j) (l j) (ContinuousMulEquiv.refl _)
      (Single j) (J j).stable) →
    ∀ (H : LocalGroup.{g}) (β : H.X ≃ₜ* (∀ j, (R j).X)),
    H.haar.map β = Measure.pi (fun j => (R j).haar) →
    let y := p.residual
    let plus := ofPacket B _ (D.E y s).posPacket
    let minus := ofPacket B _ (D.E y s).negPacket
    letI := β.toHomeomorph.secondCountableTopology
    (∃ M, OrderedCycles.Realizes β J M) ∧
    ∀ [SecondCountableTopology (B.Y.group (D.E y s).split.pos.param.group).X]
      [SecondCountableTopology (B.Y.group (D.E y s).split.neg.param.group).X]
      (M : Family.{g,max g r,o} H), OrderedCycles.Realizes β J M →
    ∀ {X' : SourceSpace F} {V' : StableSpace F} (n : LocalMatching X' V')
      (src : SchwartzBruhat (p.Levi L) → X'.tests.Test)
      (tgt : SchwartzBruhat (H.X × LeviCycles.Pair D y s) → V'.tests.Test),
    (∀ φ k, LeviIndex.Supported D y s H k → Transfer.Matches n.A (src φ) (tgt k) →
      pointTrace T 1 φ = M.full plus minus k) →
    (∀ φ k, LeviIndex.Supported D y s H k →
      ∃ (u : (∀ j, (A j).X) → X.tests.Test) (v : (∀ j, (R j).X) → V.tests.Test),
        (∀ z, C.classes.SourceTest (SchwartzBruhat.sliceSnd φ (α.symm z)) (u z)) ∧
        (∀ z, C.classes.TargetTest (toKeys D y s (SchwartzBruhat.sliceSnd k (β.symm z))) (v z)) ∧
        OrderedMatching.Charts (A := A) (B := R) m n O E u v (src φ) (tgt k) (LeviIndex.ratio D y s)) →
    CycleTarget.{u,v,w,i,g,r,o,a,g,g,g,q} T 1 Y Z σ l η Single α

end Langlands.Endoscopy.Tempered
