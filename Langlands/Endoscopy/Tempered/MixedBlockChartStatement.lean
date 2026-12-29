import Langlands.Endoscopy.Tempered.MixedBlockActionStatement
import Langlands.Endoscopy.Tempered.MixedTransferActionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered Whittaker FiniteTensor
open scoped Classical TensorProduct
universe u v w i g r o a e l z d₀ b d q

namespace MixedLevi

set_option maxHeartbeats 2400000 in
/-- The target factors, single transfers and full point normalization for
specified cycle coordinates, without a source product character identity. -/
def CycleTarget {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {x : Key K} {p : B.ProperInduction x} {L : B.GeneralLinear}
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    {P : ParabolicModel (B.group x).X (p.Levi L)} {w : P.Lift}
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w) (ε : (B.group p.residual).X)
    {s : A (B.P p.residual).I} (Y : D.OrderedCuts p.residual s)
    {c : ℕ} (Z : Fin c → LocalGroup.{e}) [∀ i, SecondCountableTopology (Z i).X]
    (σ : ∀ i, (Z i).X →* (Z i).X) (m : Fin c → ℕ)
    (η : ∀ i, (Fin (m i + 1) → (Z i).X) →* (Fin (m i + 1) → (Z i).X))
    (Single : ∀ i, SchwartzBruhat (Z i).X → ℂ → Prop)
    (α : p.GLProduct L ≃ₜ* (∀ i, Fin (m i + 1) → (Z i).X)) : Prop :=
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
          pointTrace T ε φ = LeviIndex.pointTarget D y s H stable k

end MixedLevi

set_option maxHeartbeats 5400000 in
/-- Obtain the finite period, normalized GL operator and the source cycle
character comparisons in the given Levi chart. -/
def MixedBlockChartStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    {x : Key K} (p : B.ProperInduction x) (L : B.GeneralLinear)
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (P : ParabolicModel (B.group x).X (p.Levi L)) (w : P.Lift)
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    Nonempty (B.packet p.residual).Occ →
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
    let d := fun k => B.C.dim (p.gl k)
    ∀ (α : p.GLProduct L ≃ₜ* (∀ k, G (d k)))
      (τ : Equiv.Perm I) (hd : ∀ k, d (τ k) = d k) (s : I → ZMod 2),
      (blocks p L).haar.map α = Measure.pi (fun k => μ (d k)) →
      (∀ x, α (θ x) = permuteBlocks d τ hd s (H := G) (fun n => glTwist σ n hσ) (α x)) →
    ∀ {V : I → Type z} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
      (ρ : ∀ k, Representation ℂ (G (d k)) (V k)) (_ha : ∀ k, IsAdmissible (ρ k))
      (ℓ : ∀ k, functionals (N (d k)) (χ (d k)) (ρ k)),
      (∀ k, (ρ k).IsIrreducible) →
      (∀ k, Module.finrank ℂ (functionals (N (d k)) (χ (d k)) (ρ k)) = 1) →
      (∀ k, (ℓ k).val ≠ 0) →
    let R := external ρ
    ∀ (e₀ : (p.glModel L).Equiv (R.comp α.toMonoidHom)),
    let Ω := (productFunctional (fun k => (ℓ k).val)).comp e₀.toLinearMap
    (∃ l : ℕ, 0 < l ∧ ∀ x, (⇑θ)^[l] x = x) ∧
    ∃ U : Extension θ.toMulEquiv (p.glModel L),
      Ω ≠ 0 ∧ Ω.comp U.toLinearMap = Ω ∧
      (∀ U' : Extension θ.toMulEquiv (p.glModel L), Ω.comp U'.toLinearMap = Ω → U' = U) ∧
      (∀ (M : Subgroup (p.GLProduct L)) (ψ : M →* ℂˣ),
        (∀ k (v : N (d k)), ∃ u : M, α u.val = Pi.mulSingle k v.val ∧ ψ u = χ (d k) v) →
        ∀ ω : functionals M ψ (p.glModel L), ω.val.comp U.toLinearMap = ω.val) ∧
      ∃ (C : CycleCoordinates I) (n : Fin C.n → ℕ) (hn : ∀ i k, d (C.pos ⟨i,k⟩) = n i)
        (β : p.GLProduct L ≃ₜ* (∀ i, Fin (C.m i + 1) → G (n i)))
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
        (blocks p L).haar.map β = Measure.pi (fun i => Measure.pi fun _ : Fin (C.m i + 1) => μ (n i)) ∧
        let Z : Fin C.n → LocalGroup.{e} := fun i => { X := G (n i), haar := μ (n i), identity := ⊤ }
        let σ₀ := fun i => (cycleTwist σ hσ (n i) (C.sign i)).toMonoidHom
        let ρ₀ : ∀ i, Representation ℂ (G (n i)) (V (C.pos ⟨i,0⟩)) :=
          fun i => (ρ (C.pos ⟨i,0⟩)).comp (b₀ i).toMonoidHom
        let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
          U.toLinearMap
        ∃ ha₀ : ∀ i, IsAdmissible (ρ₀ i),
          (∀ i, (ρ₀ i).IsIrreducible ∧ Nonempty (Extension (cycleTwist σ hσ (n i) (C.sign i)) (ρ₀ i))) ∧
          ∀ Single : ∀ i, SchwartzBruhat (G (n i)) → ℂ → Prop,
            (∀ i, IsBlockCharacterSource.{u,v,w,i,g,max g r,o,a,e,l,z,d₀} D (n i) σ hσ (C.sign i)
              (μ (n i)) (ρ₀ i) (ha₀ i) (N (n i)) (χ (n i)) (Single i)) →
            ∀ (s₀ : A (B.P p.residual).I) (Y : D.OrderedCuts p.residual s₀),
              CycleTarget.{u,v,w,i,g,r,o,a,e,b,d,q} T ε Y Z σ₀ C.m
                (fun i => (η i).toMonoidHom) Single β →
              CycleComparison.{u,v,w,i,g,r,o,a,e,b,d,q} T ε Y Φ

end Langlands.Endoscopy.Tempered
