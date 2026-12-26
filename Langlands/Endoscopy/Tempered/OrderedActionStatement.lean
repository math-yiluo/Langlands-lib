import Langlands.Endoscopy.Tempered.OrderedSignedSourceStatement
import Langlands.Endoscopy.Tempered.PinnedCellStatement
import Langlands.Endoscopy.Tempered.SelectedActionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart
open GenericIntertwining InducedWhittaker FiniteLocal
open scoped Classical

universe u t v k i g r o a l f b d j m q e h
universe z c₁ c₂ c₃ x₁ x₂ x₃ x₄

namespace TablePlace

set_option maxHeartbeats 2600000 in
/-- Rank-one comparison inputs in fixed product coordinates. For a parabolic
inside the connected component at the split endpoint, use its cell and a translate. -/
def OrdinaryCharts (P : TablePlace.{t,v,k,i,g,r,o,a})
    [NonarchimedeanGroup (P.B.group P.x).X] [SecondCountableTopology (P.B.group P.x).X]
    (ε : (P.B.group P.p.residual).X)
    (A : Σ H : Subgroup (linearGroup P), H →* ℂˣ)
    (B : Σ H : Subgroup (P.B.group P.p.residual).X, H →* ℂˣ)
    (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) (e : Equiv.Perm (Fin P.p.t)) : Prop :=
  let N := A.1.prod B.1
  let η := character A.2 B.2
  (Cells P.parabolic (model P).project (model P).half U χ N η ∧
    (∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) ∧
    ∀ c : P.p.Class,
      let π := P.R.linear.inducing P.p c
      let L := functionals N η π
      Nontrivial L → ∃ (Z : P.R.GenericRealization P.p c) (w : Lift Z.model.D Z.model.D),
        w.rep = (Z.model.levi (1, ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
        let τ := Z.model.rep π
        PinnedCell.{g,r,z} (P.rootWord e) U χ Z.model.D w τ
          (w.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) L) ∨
  (P.p.residual.G = Index.splitEven 0 ∧ P.parabolic ≤ P.H ∧
    (∃ (δ : (P.B.group P.x).X) (hu : U ≤ P.H),
      δ ∉ P.H ∧ δ * δ = 1 ∧ (∀ x : (P.B.group P.x).X, x ∈ P.H ∨ ∃ h : P.H, x = δ * h) ∧
      Outer.Preserves δ U χ ∧
      Cells (intersection P) (project P) (half P) (U.subgroupOf P.H)
        (χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom) N η ∧
      ∀ b, IsSmooth ((P.inducingAt b).comp (project P))) ∧
    ∀ (c : P.p.Class) (ω : functionals N η (P.R.linear.inducing P.p c)), ω.val ≠ 0 →
      ∃ (Z : P.R.GenericRealization P.p c) (w : Lift Z.model.D Z.model.D),
        w.rep = (Z.model.levi (1, ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
        let τ := Z.model.rep (P.R.linear.inducing P.p c)
        RegularLine.{g,r,z} (P.rootWord e) P.H U χ Z.model.D w τ
          (w.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) ω.val)

set_option maxHeartbeats 1600000 in
/-- Full Whittaker invariance and the generic summand assertion, including
each family obtained by finite selection on the connected group. -/
def GenericActions (P : TablePlace.{t,v,k,i,g,r,o,a})
    [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H]
    (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) : Prop :=
  (∀ (c : P.p.Class) (ℓ : functionals U χ (P.R.ind P.p c)) y,
    ℓ.val (P.R.selfMap P.p P.z c y) = ℓ.val y) ∧
  (∀ {J : Type x₁} (c : J → P.p.Class)
    (Δ : ∀ j, Splitting.{g,max g r,x₃,x₄} (P.R.ind P.p (c j))),
      FixesGeneric (fun j => P.R.selfMap P.p P.z (c j)) Δ U χ) ∧
  ∀ {J : Type x₁} {V : J → Type x₂} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (Y : ∀ j, Representation ℂ P.H (V j)) (T : ∀ j, (Y j).IntertwiningMap (Y j)),
    Selection.{t,v,k,i,g,r,o,a,c₁,c₂,c₃,x₁,x₂} P Y T →
    ∀ (M : Subgroup P.H) (ξ : M →* ℂˣ) (p : M ≃* U),
      (∀ n, (p n).val = (n.val : (P.B.group P.x).X) ∧ χ (p n) = ξ n) →
      (∀ j (ℓ : functionals M ξ (Y j)) y, ℓ.val (T j y) = ℓ.val y) ∧
      ∀ Δ : ∀ j, Splitting.{g,x₂,x₃,x₄} (Y j), FixesGeneric T Δ M ξ

end TablePlace

set_option maxHeartbeats 5000000 in
/-- An ordered parabolic and one normalization for the inducing forms,
the full self-map and every selected connected family. -/
def OrderedActionStatement : Prop :=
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
    (y.G ≠ Index.splitEven 0 → ∀ (hn : N₀ ≤ residualGroup P.B y) (b : P.residualOcc)
      (V : Type (max g r)) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (residualGroup P.B y) V), ρ.IsIrreducible →
      ∀ f : ρ.IntertwiningMap (residualRep P.B y b), Function.Injective f →
        Outer.AtMostOne (N₀.subgroupOf (residualGroup P.B y))
          (ξ.comp (Subgroup.subgroupOfEquivOfLe hn).toMonoidHom) ρ) →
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
    ∀ [NonarchimedeanGroup (P.B.group P.x).X] [SecondCountableTopology (P.B.group P.x).X]
      [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H],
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
        (∀ w s, Nonempty (LeviProduct.Matching F w s (OrderedSwap.shift I y s) D.Y)) ∧
        D.ConnectedLines ∧
        (∀ (c : P.p.Class) (ω : functionals ((Subgroup.pi Set.univ M).prod N₀)
          (character η ξ) (P.R.linear.inducing P.p c)),
          ω.val.comp (P.R.shifted P.p P.z.toWeyl P.z.s₀ ε c) = ω.val) ∧
        ∀ (U : Subgroup (P.B.group P.x).X) (ψ : U →* ℂˣ) (σ : Equiv.Perm (Fin P.p.t)),
          P.OrdinaryCharts.{t,v,k,i,g,max g r,o,a,z} ε ⟨Subgroup.pi Set.univ M,η⟩ ⟨N₀,ξ⟩ U ψ σ →
          (D.Ordinary U ψ ∨ D.CommonCell U ψ) ∧
            P.GenericActions.{t,v,k,i,g,max g r,o,a,c₁,c₂,c₃,x₁,x₂,x₃,x₄} U ψ

end Langlands.Endoscopy.Tempered
