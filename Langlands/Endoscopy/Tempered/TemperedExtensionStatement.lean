import Langlands.Endoscopy.CoTempered.OrderedLifts
import Langlands.Endoscopy.Tempered.SignedBlockLinesStatement
import Langlands.Endoscopy.Tempered.OrderedTemperedMatchingStatement
import Langlands.Endoscopy.Classification.LeviSignedTrace
import Langlands.Endoscopy.Classification.GeneralStep

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open scoped Classical
universe u t v k i g r o a l f b d z e h

set_option maxHeartbeats 4200000 in
/-- All Whittaker-normalized block twists yield the same paired extensions
on the inducing spaces. The residual character is evaluated at the full
component. Composition and representative cancellation hold on every class. -/
def TemperedExtensionStatement : Prop :=
  OrderedOrbitalStatement.{g,u} →
  OrderedImageStatement.{t,v,k,i,g,max g r,o,a} → OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S) (I : OrderedSwap.Reflections B)
    (R : D.Operators)
    {x : Key K} (p : B.Presentation x) (J : OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p),
    0 < p.t → B.Presents x → x.G.Tempered x.ψ → B.Presents p.residual → B.TrivialEndpoint →
    (∀ y : Key K, y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR1 y) →
    (∀ y : Key K, y.G = p.residual.G → y.G.Smaller x.G → y.G.Tempered y.ψ →
      B.Paired y ∧ D.ECR2 y ∧ (B.packet y).MultiplicityFree ∧
        (OrderedSwap.Outer B y → B.PairingBijection y ∧ B.EvenAction y)) →
    ∀ (N : ∀ c, Subgroup (R.linear.points c)) (χ : ∀ c, N c →* ℂˣ),
    (∀ j, B.C.dim (p.gl j) < x.G.degree →
      let c := p.gl j
      let Z := J.T c ⟨j, rfl⟩
      Z.I.IsIrreducible ∧ (⟨Z.N, Z.χ⟩ : Σ M : Subgroup (R.linear.points c), M →* ℂˣ) = ⟨N c, χ c⟩ ∧
      TemperedGLCoordinates.{g,max g r,e,h} (B.C.dim c) (R.linear.factor c).representation
        (J.θ c) (N c) (χ c)) →
    let normalized := fun U : R.linear.Twists p => U.θ = J.θ ∧ ∀ j, let c := p.gl j
          ∀ ℓ : functionals (N c) (χ c) (R.linear.factor c).representation,
            ℓ.val.comp (U.T c).toLinearMap = ℓ.val
    let L := B.packet p.residual
    (∃ U, normalized U) ∧
    ∀ U, normalized U → R.linear.Descends p J.θ J.T U ∧ R.SignedLifts p U ∧
      (∀ j, Function.Involutive (U.θ (p.gl j))) ∧
      (∀ w s, Nonempty (LeviProduct.Matching J.Q w s (OrderedSwap.shift I p.residual s) U) ∧
        J.Q.ProductIdentity U w s) ∧
      ∀ (c : p.Class) (k : L.Occ), L.toSupport k = c →
        (∀ w a, R.ScalarAt p U w a c (L.pairing k a)) ∧
        R.ChangeCancels p c ∧ R.ResidualFormula p U c k ∧ R.ExtensionMultiplicative p c

end Langlands.Endoscopy.Tempered
