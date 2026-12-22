import Langlands.Endoscopy.Tempered.GLCycleSourceStatement
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Fixed cycles of general linear representations in signed cycle coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker
open FiniteTensor

universe u v w i g r o a e l b d

/-- After the signs are moved to the last output of a cycle, fixedness forces
all slot representations to be equivalent to the first one. Its single-block
character identity then determines the normalized extension's twisted trace. -/
def MixedCycleStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi),
    (∀ y : Key K, y.G.Smaller G → y.G.Tempered y.ψ → D.ECR1 y) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] (n : ℕ), n ∈ M.blocks →
    ∀ [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
      [SecondCountableTopology (GeneralLinear n E)] [MeasurableSpace (GeneralLinear n E)]
      [BorelSpace (GeneralLinear n E)] (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (t : ZMod 2)
      (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      (m : ℕ) (η : (Fin (m + 1) → GeneralLinear n E) ≃* (Fin (m + 1) → GeneralLinear n E)),
      (∀ h j, η h j = if j = Fin.last m then cycleTwist σ hσ n t (h (finRotate (m + 1) j))
        else h (finRotate (m + 1) j)) →
    ∀ (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ),
      PreservesCharacter (cycleTwist σ hσ n t).toMonoidHom U χ →
    ∀ {V : Fin (m + 1) → Type b} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
      (ρ : ∀ j, Representation ℂ (GeneralLinear n E) (V j)) (ha : ∀ j, IsAdmissible (ρ j))
      (ℓ : ∀ j, functionals U χ (ρ j)),
      (∀ j, (ρ j).IsIrreducible) → (∀ j, Module.finrank ℂ (functionals U χ (ρ j)) = 1) →
      (∀ j, (ℓ j).val ≠ 0) →
      let τ := external ρ
      let Ω := productFunctional (fun j => (ℓ j).val)
      let ν := Measure.pi fun _ : Fin (m + 1) => μ
      Nonempty (Extension η τ) →
      n < G.degree ∧ Nonempty (τ.Equiv (external (fun _ : Fin (m + 1) => ρ 0))) ∧
      (∃ T : Extension (cycleTwist σ hσ n t) (ρ 0), (ℓ 0).val.comp T.toLinearMap = (ℓ 0).val) ∧
      ∀ Single : SchwartzBruhat (GeneralLinear n E) → ℂ → Prop,
        IsBlockCharacterSource.{u,v,w,i,g,r,o,a,e,l,b,d} D n σ hσ t μ (ρ 0) (ha 0) U χ Single →
        IsGLCycle.{l,e,e,b,b} σ hσ n m t ν η (cycleSubgroup U m) (cycleCharacter U m χ)
          τ (CycleMatch μ m Single) ∧
        (∀ f, ∃ z, CycleMatch μ m Single f z) ∧
        ∃ A : Extension η τ, Ω.comp A.toLinearMap = Ω ∧
          (∀ A' : Extension η τ, Ω.comp A'.toLinearMap = Ω → A' = A) ∧
          (∀ Λ : functionals (cycleSubgroup U m) (cycleCharacter U m χ) τ,
            Λ.val.comp A.toLinearMap = Λ.val) ∧
          ∀ f z, CycleMatch μ m Single f z →
            twistedDistribution ν τ (isAdmissible_external ρ ha) A.toLinearMap f = z

end Langlands.Endoscopy.Tempered
