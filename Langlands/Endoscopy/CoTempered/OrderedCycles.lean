import Langlands.Endoscopy.CoTempered.OrderedNormalization
import Langlands.Endoscopy.CoTempered.OrderedSingle

/-! # Building the ordered cycle data from geometric and packet inputs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketTable.Transfers HarmonicAnalysis
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open OrderedProduct OrderedResidual LeviIndex MeasureTheory Tempered OrderedNormalization
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u t v k i g r o a l f b d z

namespace OrderedCycles

/-- Occurrences, weights and representation models of the external product.
The index type of the product is allowed to have different names. -/
def Realizes {ι : Type} [Fintype ι] {Y : ι → LocalGroup.{g}} {H : LocalGroup.{g}}
    (β : H.X ≃ₜ* (∀ j, (Y j).X)) (F : ∀ j, Family.{g,r,o} (Y j)) (L : Family.{g,r,o} H) : Prop :=
  ∃ e : L.J ≃ (∀ j, (F j).J), ∀ c,
    L.weight c = ∏ j, (F j).weight (e c j) ∧
    Nonempty ((H.model (L.label c)).representation.Equiv
      ((FiniteTensor.external (fun j => ((Y j).model ((F j).label (e c j))).representation)).comp
        β.toMonoidHom))

variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {θ : ∀ b, MulAut (R.linear.points b)} {P : R.linear.Sources p θ}
    {w : p.Weyl} {c : CycleCoordinates (Fin p.t)}

/-- The groups and orbit integrals for a fixed choice of cycles, before
choosing the operators on the GL quotients. -/
structure Row (R : D.Operators) {θ : ∀ b, MulAut (R.linear.points b)}
    (P : R.linear.Sources p θ) (c : CycleCoordinates (Fin p.t)) where
  X : Fin c.n → LocalGroup.{g}
  Y : Fin c.n → LocalGroup.{g}
  [countX : ∀ j, SecondCountableTopology (X j).X]
  [countY : ∀ j, SecondCountableTopology (Y j).X]
  Γ : Fin c.n → Type g
  η : ∀ j, (X j).X →* (X j).X
  cont : ∀ j, Continuous (η j)
  O : LeviOrbitFamily.{0,g,d,g} Γ (fun j => (X j).haar) η
  E : LeviOrbitFamily.{0,g,d,g} Γ (fun j => (Y j).haar) (fun j => MonoidHom.id (Y j).X)
  α : ∀ j, (X j).X ≃ₜ* (Fin (c.m j + 1) → R.linear.points (p.gl (c.pos ⟨j,0⟩)))
  F : ∀ j, Family.{g,max g r,o} (Y j)
  geometry : ∀ j, OrderedSingle.Geometry D P X Y O E j (c.pos ⟨j,0⟩) (c.sign j)
    (c.m j) (α j) (F j).stable
  H : LocalGroup.{g}
  β : H.X ≃ₜ* (∀ j, (Y j).X)
  haar : H.haar.map β = Measure.pi fun j => (Y j).haar

attribute [instance] Row.countX Row.countY

set_option maxHeartbeats 3000000 in
/-- The original unshifted trace identity in the raw rational coordinates.
The product family is specified purely by models and weights. -/
def Equation {s : A (B.P p.residual).I} {Y : D.OrderedCuts p.residual s}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}
    (Q : R.LeviFactors p) (C : ProductChart Y m) (hc : Cycles w c)
    (T : Row.{t,v,k,i,g,r,o,a,d} R P c) : Prop :=
  letI := Q.countGL
  let A := ofPacket B _ (D.E p.residual s).posPacket
  let Z := ofPacket B _ (D.E p.residual s).negPacket
  ∃ (_ : SecondCountableTopology (B.Y.group (D.E p.residual s).split.pos.param.group).X)
    (_ : SecondCountableTopology (B.Y.group (D.E p.residual s).split.neg.param.group).X),
    letI := T.β.toHomeomorph.secondCountableTopology
    ∀ L, Realizes T.β T.F L →
    ∀ e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p,
      (∀ z j l, e z (c.pos ⟨j,l⟩) = SignedTensor.entry (fun b => ⇑(θ b)) (hc.label j l).symm
        (c.change j l) (T.α j (z j) l)) →
      (∀ y z, e (y * z) = e y * e z) →
      MeasurePreserving e (Measure.pi fun j => (T.X j).haar) (R.linear.glGroup p).haar →
      (∀ z h, (R.lift p w).act (e z, h) = (e (fun j => T.η j (z j)), h)) →
      ∀ φ h, Supported D p.residual s T.H h →
      ∀ (u : (∀ j, (T.X j).X) → X.tests.Test) (v : (∀ j, (T.Y j).X) → V.tests.Test),
        (∀ z, C.classes.SourceTest (SchwartzBruhat.sliceSnd φ (e z)) (u z)) →
        (∀ z, C.classes.TargetTest (toKeys D p.residual s (SchwartzBruhat.sliceSnd h (T.β.symm z)))
          (v z)) →
        (∀ δ : m.N.rows V.E, ∃ (f : SchwartzBruhat (∀ j, (T.X j).X))
          (g : SchwartzBruhat (∀ j, (T.Y j).X)),
          (∀ z, f z = Transfer.transferSum X.D (Transfer.rawFactor m.A) δ.val (m.reps δ) (u z)) ∧
          (∀ z, g z = Transfer.stableOrbitalIntegral V.S δ.val (V.S.representatives δ.val) (v z)) ∧
          ∀ γ, ratio D p.residual s * T.O.productSum γ f = T.E.productSum γ g) →
        pointTrace Q w s φ = L.full A Z h

variable {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

set_option maxHeartbeats 2800000 in
/-- All geometric choices and the trace normalization can be given before
choosing a descent of the standard operators. -/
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
            ∀ w c (hc : Cycles w c), ∃ J : Row.{t,v,k,i,g,r,o,a,d} R T c, Equation Q C hc J

end OrderedCycles

set_option maxHeartbeats 3000000 in
/-- Construct the target packet and the cycle transfer data used to compare
the original Levi normalization with the ordered parabolic. -/
def OrderedCyclesStatement : Prop :=
  (∀ {ι : Type} [Fintype ι] {Y : ι → LocalGroup.{g}} [∀ j, SecondCountableTopology (Y j).X]
    {H : LocalGroup.{g}} (β : H.X ≃ₜ* (∀ j, (Y j).X)), H.haar.map β = Measure.pi (fun j => (Y j).haar) →
    ∀ F : ∀ j, Family.{g,r,o} (Y j), (∃ L, OrderedCycles.Realizes β F L) ∧
      ∀ L, OrderedCycles.Realizes β F L → ∀ f,
        L.stable (Hecke.TestFunction.pullback β.toHomeomorph (SchwartzBruhat.piTensor f)) =
          ∏ j, (F j).stable (f j)) ∧
  ∀ {W : Type t} [Group W] [TopologicalSpace W] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} W)
    (G : Index (Quadratic W)), L.PacketInput G →
    ∀ {K : Option (Quadratic W)} {x : Key K}, x.G.degree ≤ G.degree →
      ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
        (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table K) S)
        (R : (L.transfer K).Operators) (p : (L.table K).Presentation x),
        ∀ J : OrderedCycles.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p,
          ∃ N : OrderedNormalization.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p,
            N.Q = J.Q ∧ N.Y = J.Y ∧ N.θ = J.θ ∧ HEq N.T J.T

end Langlands.Endoscopy.CoTempered
