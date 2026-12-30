import Langlands.Endoscopy.Tempered.MixedInducedTraceStatement
import Langlands.Endoscopy.Tempered.MixedBlockChartStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered Whittaker FiniteTensor
open scoped Classical TensorProduct
universe u v w i g r o a e l z d₀ b d q v₀ t j₀ t₀ q₀

set_option maxHeartbeats 7000000 in
/-- Derive the GL product line and its normalized transport from the individual
matrix blocks and apply the connected source calculation at the inducing classes. -/
def MixedChartTraceStatement : Prop :=
  OrderedImageStatement.{u,v,w,i,g,max g r,o,a} → OrderedLiftingStatement.{u,v,w,i,g,max g r,o,a} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a}),
    B.TrivialEndpoint → ∀ {x : Key K} (p : B.ProperInduction x),
    B.Presents x → x.G.Tempered x.ψ → B.Presents p.residual →
    let y := p.residual
    let Q := B.packet y
    (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ →
      B.Paired z ∧ (B.packet z).MultiplicityFree ∧ D.ECR2 z) →
    ∀ (I : OrderedSwap.Reflections B) (s : A (B.P y).I),
    let ε := OrderedSwap.shift I y s
    ∀ (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
    ResidualData.{u,v,w,i,g,r,o,a,j₀,t₀,q₀} B y D s ε N₀ ξ →
    (B.C.kind (B.P y).group ≠ .evenO → ∀ j, Outer.AtMostOne N₀ ξ (packetRep B y j)) →
    (∀ z : Key K, z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR1 z) →
    let two := decide (y.G = Index.splitEven 0)
    let k : ℕ := if two then 2 else 1
    let H := (B.group x).identity
    let m := H.toSubgroup.index
    let n := (B.group y).identity.toSubgroup.index
    (∑ j : Q.Occ, Module.finrank ℂ (functionals N₀ ξ (packetRep B y j))) = n ∧
    k * n = m ∧
    ∀ (L : B.GeneralLinear) [∀ j, SecondCountableTopology (L.points (p.gl j))]
      [SecondCountableTopology (B.group y).X]
      (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
      (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
      (θ : p.GLProduct L ≃ₜ* p.GLProduct L),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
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
      (τ : Equiv.Perm I) (hd : ∀ k, d (τ k) = d k) (δ : I → ZMod 2),
      (blocks p L).haar.map α = Measure.pi (fun k => μ (d k)) →
      (∀ x, α (θ x) = permuteBlocks d τ hd δ (H := G) (fun n => glTwist σ n hσ) (α x)) →
    ∀ {V : I → Type z} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
      (ρ : ∀ k, Representation ℂ (G (d k)) (V k)) (_ha : ∀ k, IsAdmissible (ρ k))
      (ℓ : ∀ k, functionals (N (d k)) (χ (d k)) (ρ k)),
      (∀ k, (ρ k).IsIrreducible) →
      (∀ k, Module.finrank ℂ (functionals (N (d k)) (χ (d k)) (ρ k)) = 1) →
      (∀ k, (ℓ k).val ≠ 0) →
    let R := external ρ
    ∀ (e₀ : (p.glModel L).Equiv (R.comp α.toMonoidHom)),
    let Ω := (productFunctional (fun k => (ℓ k).val)).comp e₀.toLinearMap
    ∀ (M : Subgroup (p.GLProduct L)) (ψ : M →* ℂˣ),
      (∀ k (v : N (d k)), ∃ u : M, α u.val = Pi.mulSingle k v.val ∧ ψ u = χ (d k) v) →
      (∀ u : M, ∀ k, α u.val k ∈ N (d k)) →
    Module.finrank ℂ (functionals M ψ (p.glModel L)) = 1 ∧
    (∃ l : ℕ, 0 < l ∧ ∀ x, (⇑θ)^[l] x = x) ∧
    ∃ U : Extension θ.toMulEquiv (p.glModel L),
      Ω ≠ 0 ∧ Ω.comp U.toLinearMap = Ω ∧
      (∀ U' : Extension θ.toMulEquiv (p.glModel L), Ω.comp U'.toLinearMap = Ω → U' = U) ∧
      (∀ ω : functionals M ψ (p.glModel L), ω.val.comp U.toLinearMap = ω.val) ∧
      ∃ (C : CycleCoordinates I) (n : Fin C.n → ℕ) (hn : ∀ i k, d (C.pos ⟨i,k⟩) = n i)
        (β : p.GLProduct L ≃ₜ* (∀ i, Fin (C.m i + 1) → G (n i)))
        (η : ∀ i, (Fin (C.m i + 1) → G (n i)) ≃* (Fin (C.m i + 1) → G (n i)))
        (b₀ : ∀ i, G (n i) ≃ₜ* G (d (C.pos ⟨i,0⟩))),
        (∀ i, n i < x.G.degree) ∧
        (∀ i, C.change i 0 = 0 ∧ C.sign i = ∑ k, δ (C.pos ⟨i,k⟩)) ∧
        (∀ i k, τ (C.pos ⟨i,k⟩) = C.pos ⟨i,finRotate (C.m i + 1) k⟩) ∧
        (∑ k, δ k * (d k : ZMod 2)) = ∑ i, C.sign i * (n i : ZMod 2) ∧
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
        ∃ ha₀ : ∀ i, IsAdmissible (ρ₀ i),
          (∀ i, (ρ₀ i).IsIrreducible ∧ Nonempty (Extension (cycleTwist σ hσ (n i) (C.sign i)) (ρ₀ i))) ∧
          ∀ Single : ∀ i, SchwartzBruhat (G (n i)) → ℂ → Prop,
            (∀ i, IsBlockCharacterSource.{u,v,w,i,g,max g r,o,a,e,l,z,d₀} D (n i) σ hσ (C.sign i)
              (μ (n i)) (ρ₀ i) (ha₀ i) (N (n i)) (χ (n i)) (Single i)) →
            ∀ (Y : D.OrderedCuts y s), OrderedResidual.Geometry Y →
              CycleTarget.{u,v,w,i,g,r,o,a,e,b,d,q} T ε Y Z σ₀ C.m
                (fun i => (η i).toMonoidHom) Single β →
              InducedSource.{u,v,w,i,g,r,o,v₀,t} p L s ε N₀ ξ T θ U M ψ

end Langlands.Endoscopy.Tempered
