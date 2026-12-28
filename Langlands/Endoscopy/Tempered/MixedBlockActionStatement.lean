import Langlands.Endoscopy.Tempered.BlockPermutationStatement
import Langlands.Endoscopy.Tempered.SignedCycleModelsStatement
import Langlands.Endoscopy.Tempered.GLCycleSourceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker
open FiniteTensor
open scoped TensorProduct
universe u v w i g r o a e l b d₀ j

/-- The normalized extension in the original GL slots of a proper Levi is
characterized by twisted character products in signed cycle coordinates.
Only the whole tensor class is required to be fixed. -/
def MixedBlockActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (X : Index (Quadratic W)) (M : X.ProperLevi),
    (∀ y : Key K, y.G.Smaller X → y.G.Tempered y.ψ → D.ECR1 y) →
  ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1), Continuous σ →
    let G := fun n => GeneralLinear n E
    ∀ [∀ n, LocallyCompactSpace (G n)] [∀ n, TotallyDisconnectedSpace (G n)]
      [∀ n, SecondCountableTopology (G n)] [∀ n, MeasurableSpace (G n)] [∀ n, BorelSpace (G n)]
      (μ : ∀ n, Measure (G n)) [∀ n, (μ n).IsHaarMeasure]
      (N : ∀ n, Subgroup (G n)) (χ : ∀ n, N n →* ℂˣ),
      (∀ n, PreservesCharacter (glTwist σ n hσ).toMonoidHom (N n) (χ n)) →
    ∀ {I : Type j} [Fintype I] [DecidableEq I] (d : I → ℕ), (∀ k, d k ∈ M.blocks) →
    ∀ (p : Equiv.Perm I) (hd : ∀ k, d (p k) = d k) (s : I → ZMod 2)
      (η : (∀ k, G (d k)) ≃ₜ* (∀ k, G (d k))),
      (∀ x, η x = permuteBlocks d p hd s (H := G) (fun n => glTwist σ n hσ) x) →
    ∃ (C : CycleCoordinates I) (n : Fin C.n → ℕ) (hn : ∀ i k, d (C.pos ⟨i,k⟩) = n i)
      (β : (∀ k, G (d k)) ≃ₜ* (∀ i, Fin (C.m i + 1) → G (n i)))
      (θ : ∀ i, (Fin (C.m i + 1) → G (n i)) ≃* (Fin (C.m i + 1) → G (n i)))
      (b₀ : ∀ i, G (n i) ≃ₜ* G (d (C.pos ⟨i,0⟩))),
      (∀ i, n i ∈ M.blocks ∧ n i < X.degree) ∧
      (∀ i, C.change i 0 = 0 ∧ C.sign i = ∑ k, s (C.pos ⟨i,k⟩)) ∧
      (∀ i k, p (C.pos ⟨i,k⟩) = C.pos ⟨i,finRotate (C.m i + 1) k⟩) ∧
      (∑ k, s k * (d k : ZMod 2)) = ∑ i, C.sign i * (n i : ZMod 2) ∧
      (∀ i x, cast (congrArg G (hn i 0)) (b₀ i x) = x) ∧
      (∀ x i k, β x i k = flipBy (glTwist σ (n i) hσ) (C.change i k)
        (cast (congrArg G (hn i k)) (x (C.pos ⟨i,k⟩)))) ∧
      (∀ x i, β (η x) i = θ i (β x i)) ∧
      (∀ i x k, θ i x k = if k = Fin.last (C.m i) then
        cycleTwist σ hσ (n i) (C.sign i) (x (finRotate (C.m i + 1) k))
        else x (finRotate (C.m i + 1) k)) ∧
    let ν := Measure.pi fun k => μ (d k)
    let μ' := fun i => Measure.pi fun _ : Fin (C.m i + 1) => μ (n i)
    ν.map β = Measure.pi μ' ∧
    ∀ {V : I → Type b} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
      (ρ : ∀ k, Representation ℂ (G (d k)) (V k)) (ha : ∀ k, IsAdmissible (ρ k))
      (ℓ : ∀ k, functionals (N (d k)) (χ (d k)) (ρ k)),
      (∀ k, (ρ k).IsIrreducible) →
      (∀ k, Module.finrank ℂ (functionals (N (d k)) (χ (d k)) (ρ k)) = 1) →
      (∀ k, (ℓ k).val ≠ 0) →
    let R := external ρ
    let Ω := productFunctional (fun k => (ℓ k).val)
    let τ : ∀ i, Representation ℂ (G (n i)) (V (C.pos ⟨i,0⟩)) :=
      fun i => (ρ (C.pos ⟨i,0⟩)).comp (b₀ i).toMonoidHom
    let Y := fun i => external (fun _ : Fin (C.m i + 1) => τ i)
    Nonempty (Extension η.toMulEquiv R) →
    ∃ (A : Extension η.toMulEquiv R) (ha₀ : ∀ i, IsAdmissible (τ i)),
      Ω ≠ 0 ∧ Ω.comp A.toLinearMap = Ω ∧
      (∀ A' : Extension η.toMulEquiv R, Ω.comp A'.toLinearMap = Ω → A' = A) ∧
      (∀ L : Module.Dual ℂ (⨂[ℂ] k, V k),
        (∀ k (u : N (d k)) x, L (R (Pi.mulSingle k u.val) x) = (χ (d k) u : ℂ) * L x) →
        L.comp A.toLinearMap = L) ∧
      (∃ T : ∀ k, V (p k) ≃ₗ[ℂ] V k,
        (∀ k, (ℓ k).val.comp (T k).toLinearMap = (ℓ (p k)).val) ∧
        (∀ k g x, T k (ρ (p k) g x) = ρ k (flipBy (glTwist σ (d k) hσ) (s k)
          (cast (congrArg G (hd k)) g)) (T k x)) ∧
        ∀ x : ∀ k, V k, A (⨂ₜ[ℂ] k, x k) = ⨂ₜ[ℂ] k, T k (x (p k))) ∧
      (∀ (δ : (∀ k, G (d k)) ≃* (∀ k, G (d k))) (A' : Extension δ R)
        (A'' : Extension (η.toMulEquiv.trans δ) R),
        Ω.comp A'.toLinearMap = Ω → Ω.comp A''.toLinearMap = Ω → ∀ x, A'' x = A' (A x)) ∧
      Nonempty (R.Equiv ((external Y).comp β.toMonoidHom)) ∧
      (∀ i, (τ i).IsIrreducible ∧ Nonempty (Extension (cycleTwist σ hσ (n i) (C.sign i)) (τ i))) ∧
      ∀ Single : ∀ i, SchwartzBruhat (G (n i)) → ℂ → Prop,
        (∀ i, IsBlockCharacterSource.{u,v,w,i,g,r,o,a,e,l,b,d₀} D (n i) σ hσ (C.sign i)
          (μ (n i)) (τ i) (ha₀ i) (N (n i)) (χ (n i)) (Single i)) →
        let Match := fun i => CycleMatch (μ (n i)) (C.m i) (Single i)
        (∀ i f, ∃ z, Match i f z) ∧
        (∀ A' : Extension η.toMulEquiv R, A' = A ↔
          ∀ (f : ∀ i, SchwartzBruhat (Fin (C.m i + 1) → G (n i))) (z : Fin C.n → ℂ),
            (∀ i, Match i (f i) (z i)) →
            twistedDistribution ν R (isAdmissible_external ρ ha) A'.toLinearMap
              (Hecke.TestFunction.pullback β.toHomeomorph (SchwartzBruhat.piTensor f)) = ∏ i, z i) ∧
        ∃ T : ∀ i, Extension (θ i) (Y i),
          (∀ i (ω : functionals (cycleSubgroup (N (n i)) (C.m i))
              (cycleCharacter (N (n i)) (C.m i) (χ (n i))) (Y i)),
            ω.val.comp (T i).toLinearMap = ω.val) ∧
          ∀ (e : R.Equiv ((external Y).comp β.toMonoidHom)) x,
            e (A x) = PiTensorProduct.map (fun i => (T i).toLinearMap) (e x)

end Langlands.Endoscopy.Tempered
