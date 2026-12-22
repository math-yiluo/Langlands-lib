import Langlands.Endoscopy.Tempered.MixedCycleStatement

/-! # Fixed factors of a Levi class in signed cycle coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker
open FiniteTensor

universe h p c y x u v w i g r o a e l b d

/-- Recover extensions of all the grouped factors from a fixed Levi class.
In a GL cycle chart with possibly different slot models, recover the repeated
model and the spectral input for `CycleNormalizationStatement`. -/
def MixedLeviCycleStatement : Prop :=
  ∀ {L : Type h} [Group L] (s : L ≃* L) {ι : Type c} [Fintype ι] [DecidableEq ι]
    {H : ι → Type p} [∀ j, Group (H j)] (α : L ≃* (∀ j, H j)) (θ : ∀ j, H j ≃* H j),
    (∀ h j, α (s h) j = θ j (α h j)) →
  ∀ {V : ι → Type y} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ (H j) (V j)) {X : Type x} [AddCommGroup X] [Module ℂ X]
    (π : Representation ℂ L X) (_ : π.Equiv ((external ρ).comp α.toMonoidHom)),
    (∀ j, (ρ j).IsIrreducible) → Nonempty (Representation.Equiv (π.comp s.symm.toMonoidHom) π) →
    (∀ j, Nonempty (Extension (θ j) (ρ j))) ∧
  ∀ (j : ι) [TopologicalSpace (H j)] [MeasurableSpace (H j)]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi),
    (∀ y : Key K, y.G.Smaller G → y.G.Tempered y.ψ → D.ECR1 y) →
  ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] (n : ℕ), n ∈ M.blocks →
  ∀ [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
    [SecondCountableTopology (GeneralLinear n E)] [MeasurableSpace (GeneralLinear n E)]
    [BorelSpace (GeneralLinear n E)] (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (t : ZMod 2)
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
    (m : ℕ) (β : H j ≃ₜ* (Fin (m + 1) → GeneralLinear n E)),
    (∀ h k, β (θ j h) k = if k = Fin.last m then cycleTwist σ hσ n t (β h (finRotate (m + 1) k))
      else β h (finRotate (m + 1) k)) →
  ∀ (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ),
    PreservesCharacter (cycleTwist σ hσ n t).toMonoidHom U χ →
  ∀ {Y : Fin (m + 1) → Type b} [∀ k, AddCommGroup (Y k)] [∀ k, Module ℂ (Y k)]
    (τ : ∀ k, Representation ℂ (GeneralLinear n E) (Y k)) (ha : ∀ k, IsAdmissible (τ k))
    (ℓ : ∀ k, functionals U χ (τ k)),
    (∀ k, (τ k).IsIrreducible) → (∀ k, Module.finrank ℂ (functionals U χ (τ k)) = 1) →
    (∀ k, (ℓ k).val ≠ 0) →
    Nonempty (Representation.Equiv ((ρ j).comp β.symm.toMonoidHom) (external τ)) →
    n < G.degree ∧ Nonempty (Representation.Equiv ((ρ j).comp β.symm.toMonoidHom)
      (external (fun _ : Fin (m + 1) => τ 0))) ∧
  ∀ (ν : Measure (H j)) (N : Subgroup (H j)) (ψ : N →* ℂˣ) (axis : cycleSubgroup U m →* N),
    ν.map β = Measure.pi (fun _ : Fin (m + 1) => μ) →
    (∀ h, β (axis h) = (h : Fin (m + 1) → GeneralLinear n E)) →
    (∀ h, ψ (axis h) = cycleCharacter U m χ h) →
  ∀ Single : SchwartzBruhat (GeneralLinear n E) → ℂ → Prop,
    IsBlockCharacterSource.{u,v,w,i,g,r,o,a,e,l,b,d} D n σ hσ t μ (τ 0) (ha 0) U χ Single →
  ∀ Match : SchwartzBruhat (H j) → ℂ → Prop,
    (∀ f z, Match f z ↔ CycleMatch μ m Single (Hecke.TestFunction.pullback β.symm.toHomeomorph f) z) →
    IsGLCycle.{l,e,p,b,y} σ hσ n m t ν (θ j) N ψ (ρ j) Match

end Langlands.Endoscopy.Tempered
