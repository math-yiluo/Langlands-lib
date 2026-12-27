import Langlands.Endoscopy.Tempered.OrderedActionStatement
import Langlands.Endoscopy.CoTempered.OrderedLifts

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open GenericIntertwining InducedWhittaker FiniteLocal
open scoped Classical

universe u t v k i g r o a l f b d j m q e h
universe z c₁ c₂ c₃ x₁ x₂ x₃ x₄
universe z₀

set_option maxHeartbeats 5500000 in
/-- The unweighted shifted tensor has the residual character on every
inducing Whittaker form. The paired operator fixes the forms, and on
ordinary charts the self-map fixes generic summands. -/
def TemperedTransportStatement : Prop :=
  OrderedOrbitalStatement.{g,u} →
  OrderedImageStatement.{t,v,k,i,g,max g r,o,a} → OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a} →
  ∀ (P : TablePlace.{t,v,k,i,g,max g r,o,a}) {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} P.B S) (I : OrderedSwap.Reflections P.B)
    (J : OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d,z₀} A P.R P.p),
    let y := P.p.residual
    let ε := OrderedSwap.shift I y P.z.s₀
    0 < P.p.t → P.B.Presents P.x → P.x.G.Tempered P.x.ψ → P.B.Presents y →
    P.B.TrivialEndpoint →
    (∀ z : Key P.K, z.G.Smaller P.x.G → z.G.Tempered z.ψ → P.D.ECR1 z) →
    (∀ z : Key P.K, z.G = y.G → z.G.Smaller P.x.G → z.G.Tempered z.ψ →
      P.B.Paired z ∧ P.D.ECR2 z ∧ (P.B.packet z).MultiplicityFree ∧
        (OrderedSwap.Outer P.B z → P.B.PairingBijection z ∧ P.B.EvenAction z)) →
    ∀ (N₀ : Subgroup (P.B.group y).X) (ξ : N₀ →* ℂˣ),
    (y.G = Index.splitEven 0 → Nonempty P.residualOcc) →
    (y.G ≠ Index.splitEven 0 → ∃ h₀ : N₀ ≤ residualGroup P.B y,
      ResidualSelection.{t,v,k,i,g,max g r,o,j,m,q} P.B y N₀ ξ h₀) →
    (y.G ≠ Index.splitEven 0 → ∀ (hn : N₀ ≤ residualGroup P.B y) (b : P.residualOcc)
      (V : Type (max g r)) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (residualGroup P.B y) V), ρ.IsIrreducible →
      ∀ f : ρ.IntertwiningMap (residualRep P.B y b), Function.Injective f →
        Outer.AtMostOne (N₀.subgroupOf (residualGroup P.B y))
          (ξ.comp (Subgroup.subgroupOfEquivOfLe hn).toMonoidHom) ρ) →
    (OrderedSwap.Outer P.B y → P.z.s₀ ∉ (P.B.P y).family.plus →
      DetectsOuterGeneric P.B y P.D P.z.s₀ ε N₀ ξ) →
    ∀ (N : ∀ c, Subgroup (P.R.linear.points c)) (χ : ∀ c, N c →* ℂˣ),
    (∀ j, P.B.C.dim (P.p.gl j) < P.x.G.degree →
      let c := P.p.gl j
      let Z := J.T c ⟨j, rfl⟩
      Z.I.IsIrreducible ∧ (⟨Z.N, Z.χ⟩ : Σ M : Subgroup (P.R.linear.points c), M →* ℂˣ) = ⟨N c, χ c⟩ ∧
      TemperedGLCoordinates.{g,max g r,e,h} (P.B.C.dim c) (P.R.linear.factor c).representation
        (J.θ c) (N c) (χ c)) →
    ∀ [NonarchimedeanGroup (P.B.group P.x).X] [SecondCountableTopology (P.B.group P.x).X]
      [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H],
    let M := fun j => N (P.p.gl j)
    let η := DirectProduct.whittakerCharacter M (fun j => χ (P.p.gl j))
    let forms := fun c => functionals ((Subgroup.pi Set.univ M).prod N₀)
      (character η ξ) (P.R.linear.inducing P.p c)
    let normalized := fun T : P.R.linear.Twists P.p => T.θ = J.θ ∧ ∀ j, let c := P.p.gl j
          ∀ ℓ : functionals (N c) (χ c) (P.R.linear.factor c).representation,
            ℓ.val.comp (T.T c).toLinearMap = ℓ.val
    (∃ T, normalized T) ∧
    (∀ T, normalized T → ∀ (c : P.p.Class) (k : P.residualOcc), (P.B.packet y).toSupport k = c →
      ∀ (ω : forms c) v, ω.val (TensorProduct.map (T.signed P.z.toWeyl).toLinearMap
        (((P.B.group y).model c.val).representation ε) v) = P.B.sign y k P.z.s₀ * ω.val v) ∧
    (∀ (c : P.p.Class) (ω : forms c),
      ω.val.comp (P.R.shifted P.p P.z.toWeyl P.z.s₀ ε c) = ω.val) ∧
    ∀ T, normalized T → ∃ D : P.SignedSource.{t,v,k,i,g,max g r,o,a,j,m,q,e,h},
      D.Y = T ∧ D.θ = J.θ ∧ D.ε = ε ∧ D.F = J.Q ∧ D.ConnectedLines ∧
      (⟨D.N₀, D.ξ⟩ : Σ H : Subgroup (P.B.group y).X, H →* ℂˣ) = ⟨N₀, ξ⟩ ∧
      (⟨D.A, D.α⟩ : Σ H : Subgroup (P.R.linear.tuples P.p), H →* ℂˣ) =
        ⟨Subgroup.pi Set.univ M, η⟩ ∧
        ∀ (U : Subgroup (P.B.group P.x).X) (ψ : U →* ℂˣ) (σ : Equiv.Perm (Fin P.p.t)),
          P.OrdinaryCharts.{t,v,k,i,g,max g r,o,a,z} ε ⟨Subgroup.pi Set.univ M,η⟩ ⟨N₀,ξ⟩ U ψ σ →
          (D.Ordinary U ψ ∨ D.CommonCell U ψ) ∧
            P.GenericActions.{t,v,k,i,g,max g r,o,a,c₁,c₂,c₃,x₁,x₂,x₃,x₄} U ψ

end Langlands.Endoscopy.Tempered
