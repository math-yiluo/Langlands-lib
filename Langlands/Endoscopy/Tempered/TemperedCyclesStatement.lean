import Langlands.Endoscopy.CoTempered.OrderedLifts
import Langlands.Endoscopy.Tempered.SignedBlockLinesStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open scoped Classical
universe u t v k i g r o a l f b d z e h

set_option maxHeartbeats 3200000 in
/-- Transfer on the ordered cycles of a proper tempered presentation.
The source normalization is characterized on the GL Whittaker lines.
The orbit comparison keeps the given Levi factors and ordered cuts. -/
def TemperedCyclesStatement : Prop :=
  OrderedOrbitalStatement.{g,u} → Transfer.OrbitalStatement.{u} → Transfer.MatchingStatement.{u} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S) (R : D.Operators)
    {x : Key K} (p : B.Presentation x) (J : OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p),
    0 < p.t → B.Presents x → x.G.Tempered x.ψ → B.Presents p.residual → B.TrivialEndpoint →
    (∀ y : Key K, y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR1 y) →
    (∀ y : Key K, y.G = p.residual.G → y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR2 y) →
    ∀ (N : ∀ c, Subgroup (R.linear.points c)) (χ : ∀ c, N c →* ℂˣ),
    (∀ j, B.C.dim (p.gl j) < x.G.degree →
      let c := p.gl j
      let Z := J.T c ⟨j, rfl⟩
      Z.I.IsIrreducible ∧ (⟨Z.N, Z.χ⟩ : Σ M : Subgroup (R.linear.points c), M →* ℂˣ) = ⟨N c, χ c⟩ ∧
      TemperedGLCoordinates.{g,max g r,e,h} (B.C.dim c) (R.linear.factor c).representation
        (J.θ c) (N c) (χ c)) →
    (p.residual.G.Smaller x.G ∧ p.residual.G.Tempered p.residual.ψ ∧ D.ECR2 p.residual) ∧
    (∀ w m, (R.lift p w).act m = OrderedLifts.signed R p J.θ w m) ∧
    (∀ s, OrderedResidual.Geometry (J.Y s)) ∧
    (∃ U, R.linear.Descends p J.θ J.T U) ∧
    ∀ U : R.linear.Twists p,
      let normalized := U.θ = J.θ ∧ ∀ j, let c := p.gl j
          ∀ ℓ : functionals (N c) (χ c) (R.linear.factor c).representation,
            ℓ.val.comp (U.T c).toLinearMap = ℓ.val
      (R.linear.Descends p J.θ J.T U ↔ normalized) ∧
      (normalized → ∀ w s ε, Nonempty (OrderedLevi.Orbital.{t,v,k,i,g,r,o,a,d} J.Q U w (J.Y s) ε))

end Langlands.Endoscopy.Tempered
