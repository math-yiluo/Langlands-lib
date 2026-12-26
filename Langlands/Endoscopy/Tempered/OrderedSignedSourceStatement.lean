import Langlands.Endoscopy.Tempered.OrderedTemperedMatchingStatement
import Langlands.Endoscopy.Tempered.SignedPlaceActionStatement
import Langlands.Endoscopy.Tempered.CharacterProductStatement
import Langlands.Endoscopy.CoTempered.ComponentOrderedFibers

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart
open scoped Classical

universe u t v k i g r o a l f b d j m q e h

set_option maxHeartbeats 3600000 in
/-- Realize the ordered parabolic and the inducing data of the generic
calculation with one common normalized descent. -/
def OrderedSignedSourceStatement : Prop :=
  OrderedImageStatement.{t,v,k,i,g,max g r,o,a} → OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a} →
  ∀ (P : TablePlace.{t,v,k,i,g,max g r,o,a}) {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} P.B S) (I : OrderedSwap.Reflections P.B)
    (F : P.R.LeviFactors P.p),
    let y := P.p.residual
    let ε := OrderedSwap.shift I y P.z.s₀
    0 < P.p.t → P.B.Presents P.x → P.x.G.Tempered P.x.ψ → P.B.Presents y →
    (∀ z : Key P.K, z.G = y.G → z.G.Smaller P.x.G → z.G.Tempered z.ψ →
      P.B.Paired z ∧ P.D.ECR2 z ∧ (P.B.packet z).MultiplicityFree ∧
        (OrderedSwap.Outer P.B z → P.B.PairingBijection z ∧ P.B.EvenAction z)) →
    ∀ (N₀ : Subgroup (P.B.group y).X) (ξ : N₀ →* ℂˣ),
    (y.G = Index.splitEven 0 → P.B.TrivialEndpoint ∧ Nonempty P.residualOcc) →
    (y.G ≠ Index.splitEven 0 → ∃ h₀ : N₀ ≤ residualGroup P.B y,
      ResidualSelection.{t,v,k,i,g,max g r,o,j,m,q} P.B y N₀ ξ h₀) →
    (OrderedSwap.Outer P.B y → P.z.s₀ ∉ (P.B.P y).family.plus →
      DetectsOuterGeneric P.B y P.D P.z.s₀ ε N₀ ξ) →
    ∀ (θ : ∀ c, MulAut (P.R.linear.points c)) (N : ∀ c, Subgroup (P.R.linear.points c))
      (χ : ∀ c, N c →* ℂˣ),
    (∀ w z, (P.R.lift P.p w).act z =
      (fun j => SignedTensor.entry (fun c => ⇑(θ c)) (SignedTensor.source w.preserves j)
        (w.flip j) (z.1 (w.perm.symm j)), z.2)) →
    (∀ j, P.B.C.dim (P.p.gl j) < P.x.G.degree →
      let c := P.p.gl j
      TemperedGLCoordinates.{g,max g r,e,h} (P.B.C.dim c) (P.R.linear.factor c).representation
        (θ c) (N c) (χ c)) →
    (∃ na : NonarchimedeanGroup (P.B.group P.x).X,
      letI := na
      ∀ c : P.p.Class, ∃ (Z : P.R.GenericRealization P.p c)
        (H : ArthurOperatorData.{g,max g r,u,f,b,0} (Z.model.rep (P.R.linear.inducing P.p c))
          Z.lift Z.scalar Z.family),
        HEq H.lifts.F A.P.F ∧ HEq H.lifts.E (baseExtension A.P.F) ∧ HEq H.lifts.ψ A.ψF) →
    ∀ Y : ∀ s, P.D.OrderedCuts y s, (∀ s, OrderedResidual.Geometry (Y s)) →
    (∀ U : P.R.linear.Twists P.p, U.θ = θ →
      (∀ j, let c := P.p.gl j
            ∀ ℓ : functionals (N c) (χ c) (P.R.linear.factor c).representation,
              ℓ.val.comp (U.T c).toLinearMap = ℓ.val) →
      ∀ w s, Nonempty (OrderedLevi.Orbital.{t,v,k,i,g,r,o,a,d} F U w (Y s)
        (OrderedSwap.shift I y s))) →
    let M := fun j => N (P.p.gl j)
    let η := DirectProduct.whittakerCharacter M (fun j => χ (P.p.gl j))
    ∃ C : OrderedSwap.Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A P.R P.p,
      C.θ = θ ∧ C.F = F ∧ C.Y = Y ∧
      (∀ s, Generic.ProductECR P.B (P.B.packet y) (P.D.E y s)) ∧
      ∃ D : P.SignedSource.{t,v,k,i,g,max g r,o,a,j,m,q,e,h},
        D.ε = ε ∧ D.F = F ∧ P.R.linear.Descends P.p C.θ C.T D.Y ∧
        (⟨D.N₀, D.ξ⟩ : Σ H : Subgroup (P.B.group y).X, H →* ℂˣ) = ⟨N₀, ξ⟩ ∧
        (⟨D.A, D.α⟩ : Σ H : Subgroup (P.R.linear.tuples P.p), H →* ℂˣ) =
          ⟨Subgroup.pi Set.univ M, η⟩ ∧
        ∀ w s, Nonempty (LeviProduct.Matching F w s (OrderedSwap.shift I y s) D.Y)

end Langlands.Endoscopy.Tempered
