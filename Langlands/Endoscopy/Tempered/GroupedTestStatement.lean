import Langlands.Endoscopy.Tempered.GroupedTraceStatement
import Langlands.Endoscopy.Tempered.MixedBlockChartStatement

/-! # A detecting character test on grouped tempered GL factors -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered Whittaker FiniteTensor
open scoped Classical TensorProduct
universe u v w i g r o a e l z d₀ b d q

open CoTempered.PairedExtension

namespace GroupedLevi
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : GroupedLevi B x)
    {X : LocalGroup.{g}} {gl : LocalGroup.Irr.{g,max g r} X}
    (M : Model B p.residual (B.group x) X gl) (ε : (B.group p.residual).X)

/-- The operator after removing the residual multiplier of the lift. -/
def original (c : (B.packet p.residual).Support) :=
  (PairedExtension.levi B p.residual gl c (1, ε⁻¹)).comp (M.op c).extension.toLinearMap

/-- The inducing character with the index on points and the original operator. -/
def pointTrace (φ : SchwartzBruhat (X.X × (B.group p.residual).X)) : ℂ :=
  letI := M.countGL
  letI := M.countRes
  (↑(B.pointIndex (B.P p.residual).group) : ℂ)⁻¹ *
    ∑ j : (B.packet p.residual).Occ, B.sign p.residual j (B.P p.residual).sArthur *
      let c := (B.packet p.residual).toSupport j
      twistedDistribution (X.haar.prod (B.group p.residual).haar)
        (PairedExtension.levi B p.residual gl c) (M.adm c) (p.original M ε c) φ

set_option maxHeartbeats 2400000 in
/-- Single transfers, stable target factorization and the full matching law in
cycle coordinates and the ordered residual coordinates. -/
def CycleTarget {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {s : A (B.P p.residual).I} (Y : D.OrderedCuts p.residual s)
    {c : ℕ} (Z : Fin c → LocalGroup.{e}) [∀ i, SecondCountableTopology (Z i).X]
    (σ : ∀ i, (Z i).X →* (Z i).X) (m : Fin c → ℕ)
    (η : ∀ i, (Fin (m i + 1) → (Z i).X) →* (Fin (m i + 1) → (Z i).X))
    (Single : ∀ i, SchwartzBruhat (Z i).X → ℂ → Prop)
    (α : X.X ≃ₜ* (∀ i, Fin (m i + 1) → (Z i).X)) : Prop :=
  let y := p.residual
  ∃ (R : Fin c → LocalGroup.{b}) (hr : ∀ i, SecondCountableTopology (R i).X)
    (Γ : Fin c → Type d),
    letI := hr
    let ν := fun i => Measure.pi (fun _ : Fin (m i + 1) => (Z i).haar)
    ∃ (O : LeviOrbitFamily.{0,e,q,d} Γ ν η)
      (E : LeviOrbitFamily.{0,b,q,d} Γ (fun i => (R i).haar) (fun i => MonoidHom.id (R i).X))
      (S : ∀ i, Distribution (R i).X),
      (∀ i, HasSingleTransfer O E i (Z i).haar (σ i) (m i) (ContinuousMulEquiv.refl _)
        (Single i) (S i)) ∧
      ∃ (H : LocalGroup.{g}) (β : H.X ≃ₜ* (∀ i, (R i).X)) (stable : Distribution H.X),
        (∀ h : ∀ i, SchwartzBruhat (R i).X,
          stable (Hecke.TestFunction.pullback β.toHomeomorph (SchwartzBruhat.piTensor h)) =
            ∏ i, S i (h i)) ∧
        ∀ φ k, LeviIndex.Supported D y s H k →
          (∀ γ δ, LeviIndex.ratio D y s * O.productSum γ (Hecke.TestFunction.pullback
            α.symm.toHomeomorph (Distribution.partialApplySnd (OrderedResidual.source Y δ) φ)) =
            E.productSum γ (Hecke.TestFunction.pullback β.symm.toHomeomorph
              (Distribution.partialApplySnd (OrderedResidual.target Y δ) k))) →
          p.pointTrace M ε φ = LeviIndex.pointTarget D y s H stable k

end GroupedLevi

set_option maxHeartbeats 5800000 in
/-- The normalized extension and a common detecting test from a chart of the
whole first factor, lower character identities and the target data. -/
def GroupedTestStatement : Prop :=
  OrderedImageStatement.{u,v,w,i,g,max g r,o,a} → OrderedLiftingStatement.{u,v,w,i,g,max g r,o,a} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a}),
    B.TrivialEndpoint → ∀ {x : Key K} (p : GroupedLevi B x)
    {X : LocalGroup.{g}} {gl : LocalGroup.Irr.{g,max g r} X}
    (M : Model B p.residual (B.group x) X gl) (θ : X.X ≃ₜ* X.X) (ε : (B.group p.residual).X),
    M.Lifts θ.toMulEquiv ε → Nonempty (B.packet p.residual).Occ →
    p.residual.G.Tempered p.residual.ψ →
    (∀ y : Key K, y.G = p.residual.G → y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR2 y) →
    (∀ y : Key K, y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR1 y) →
  ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1), Continuous σ →
    let G := fun n => GeneralLinear n E
    ∀ [∀ n, LocallyCompactSpace (G n)] [∀ n, TotallyDisconnectedSpace (G n)]
      [∀ n, SecondCountableTopology (G n)] [∀ n, MeasurableSpace (G n)] [∀ n, BorelSpace (G n)]
      (μ : ∀ n, Measure (G n)) [∀ n, (μ n).IsHaarMeasure]
      (N : ∀ n, Subgroup (G n)) (χ : ∀ n, N n →* ℂˣ),
      (∀ n, PreservesCharacter (glTwist σ n hσ).toMonoidHom (N n) (χ n)) →
    let I := Fin p.t
    let d := p.width
    ∀ (α : X.X ≃ₜ* (∀ k, G (d k)))
      (τ : Equiv.Perm I) (hd : ∀ k, d (τ k) = d k) (s : I → ZMod 2),
      X.haar.map α = Measure.pi (fun k => μ (d k)) →
      (∀ x, α (θ x) = permuteBlocks d τ hd s (H := G) (fun n => glTwist σ n hσ) (α x)) →
    ∀ {V : I → Type z} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
      (ρ : ∀ k, Representation ℂ (G (d k)) (V k)) (_ha : ∀ k, IsAdmissible (ρ k))
      (ℓ : ∀ k, functionals (N (d k)) (χ (d k)) (ρ k)),
      (∀ k, (ρ k).IsIrreducible) →
      (∀ k, Module.finrank ℂ (functionals (N (d k)) (χ (d k)) (ρ k)) = 1) →
      (∀ k, (ℓ k).val ≠ 0) →
    let R := external ρ
    ∀ (e₀ : ((X.model gl).representation).Equiv (R.comp α.toMonoidHom)),
    let Ω := (productFunctional (fun k => (ℓ k).val)).comp e₀.toLinearMap
    (∃ l : ℕ, 0 < l ∧ ∀ x, (⇑θ)^[l] x = x) ∧
    ∃ U : Extension θ.toMulEquiv ((X.model gl).representation),
      Ω ≠ 0 ∧ Ω.comp U.toLinearMap = Ω ∧
      (∀ U' : Extension θ.toMulEquiv ((X.model gl).representation), Ω.comp U'.toLinearMap = Ω → U' = U) ∧
      (∀ (M : Subgroup X.X) (ψ : M →* ℂˣ),
        (∀ k (v : N (d k)), ∃ u : M, α u.val = Pi.mulSingle k v.val ∧ ψ u = χ (d k) v) →
        (∀ u : M, ∀ k, α u.val k ∈ N (d k)) →
        Module.finrank ℂ (functionals M ψ (X.model gl).representation) = 1 ∧
        ∀ ω : functionals M ψ (X.model gl).representation, ω.val.comp U.toLinearMap = ω.val) ∧
      ∃ (C : CycleCoordinates I) (n : Fin C.n → ℕ) (hn : ∀ i k, d (C.pos ⟨i,k⟩) = n i)
        (β : X.X ≃ₜ* (∀ i, Fin (C.m i + 1) → G (n i)))
        (η : ∀ i, (Fin (C.m i + 1) → G (n i)) ≃* (Fin (C.m i + 1) → G (n i)))
        (b₀ : ∀ i, G (n i) ≃ₜ* G (d (C.pos ⟨i,0⟩))),
        (∀ i, n i < x.G.degree) ∧
        (∀ i, C.change i 0 = 0 ∧ C.sign i = ∑ k, s (C.pos ⟨i,k⟩)) ∧
        (∀ i k, τ (C.pos ⟨i,k⟩) = C.pos ⟨i,finRotate (C.m i + 1) k⟩) ∧
        (∑ k, s k * (d k : ZMod 2)) = ∑ i, C.sign i * (n i : ZMod 2) ∧
        (∀ i x, cast (congrArg G (hn i 0)) (b₀ i x) = x) ∧
        (∀ x i k, β x i k = flipBy (glTwist σ (n i) hσ) (C.change i k)
          (cast (congrArg G (hn i k)) (α x (C.pos ⟨i,k⟩)))) ∧
        (∀ x i, β (θ x) i = η i (β x i)) ∧
        (∀ i x k, η i x k = if k = Fin.last (C.m i) then
          cycleTwist σ hσ (n i) (C.sign i) (x (finRotate (C.m i + 1) k))
          else x (finRotate (C.m i + 1) k)) ∧
        X.haar.map β = Measure.pi (fun i => Measure.pi fun _ : Fin (C.m i + 1) => μ (n i)) ∧
        let Z : Fin C.n → LocalGroup.{e} := fun i => { X := G (n i), haar := μ (n i), identity := ⊤ }
        let σ₀ := fun i => (cycleTwist σ hσ (n i) (C.sign i)).toMonoidHom
        let ρ₀ : ∀ i, Representation ℂ (G (n i)) (V (C.pos ⟨i,0⟩)) :=
          fun i => (ρ (C.pos ⟨i,0⟩)).comp (b₀ i).toMonoidHom
        ∃ ha₀ : ∀ i, IsAdmissible (ρ₀ i),
          (∀ i, (ρ₀ i).IsIrreducible ∧ Nonempty (Extension (cycleTwist σ hσ (n i) (C.sign i)) (ρ₀ i))) ∧
          ∀ Single : ∀ i, SchwartzBruhat (G (n i)) → ℂ → Prop,
            (∀ i, IsBlockCharacterSource.{u,v,w,i,g,max g r,o,a,e,l,z,d₀} D (n i) σ hσ (C.sign i)
              (μ (n i)) (ρ₀ i) (ha₀ i) (N (n i)) (χ (n i)) (Single i)) →
            ∀ (s₀ : A (B.P p.residual).I) (Y : D.OrderedCuts p.residual s₀),
              OrderedResidual.Geometry Y →
              GroupedLevi.CycleTarget.{u,v,w,i,g,r,o,a,e,b,d,q} p M ε Y Z σ₀ C.m
                (fun i => (η i).toMonoidHom) Single β →
              p.TestIdentity M (θ := θ) U s₀ ε D

end Langlands.Endoscopy.Tempered

