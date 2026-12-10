import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageProof

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Intertwining maps from the same decreasing discrete series induction with irreducible
images have the same kernel. The two targets may be different inductions. -/
def DiscreteSeriesStandardKernelFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (δ : Blocks F B),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock S (δ i) t) →
    ∀ s : Fin B.length → ℂ, Antitone (fun i => (s i).re) →
    ∀ {B₁ B₂ : BlockShape N} {δ₁ : Blocks F B₁} {δ₂ : Blocks F B₂}
      {s₁ : Fin B₁.length → ℂ} {s₂ : Fin B₂.length → ℂ}
      (A₁ : InducedMap δ s δ₁ s₁) (A₂ : InducedMap δ s δ₂ s₂),
      HasIrreducibleImage (inducedRep δ s) (inducedLie δ s) A₁.1 →
      HasIrreducibleImage (inducedRep δ s) (inducedLie δ s) A₂.1 →
      LinearMap.ker A₁.1 = LinearMap.ker A₂.1

/-- Comparison with the kernel of the longest normalized operator. -/
theorem discreteSeriesStandardKernelFor_of {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hQ : LanglandsQuotientImageFor F S) :
    DiscreteSeriesStandardKernelFor F S := by
  intro N B δ hδ s hs B₁ B₂ δ₁ δ₂ s₁ s₂ A₁ A₂ h₁ h₂
  obtain ⟨⟨P, hP, hreg⟩, hmax⟩ := hQ 1 N B δ hδ s hs
  obtain ⟨hK, hproper, hgreatest⟩ := hmax (P.value s) ⟨P, hP, hreg, rfl⟩
  have heq₁ : LinearMap.ker (P.value s).1 = LinearMap.ker A₁.1 :=
    (h₁.2 _ hK (hgreatest _ (isGKSubmodule_ker A₁) h₁.1)).resolve_right hproper
  have heq₂ : LinearMap.ker (P.value s).1 = LinearMap.ker A₂.1 :=
    (h₂.2 _ hK (hgreatest _ (isGKSubmodule_ker A₂) h₂.1)).resolve_right hproper
  exact heq₁.symm.trans heq₂

/-- Kernel comparison for standard inductions over the two archimedean fields. -/
def DiscreteSeriesStandardKernelStatement : Prop :=
  DiscreteSeriesStandardKernelFor ℝ realParameterSystem ∧
    DiscreteSeriesStandardKernelFor ℂ complexParameterSystem

/-- The kernel comparison over `ℝ` and `ℂ` follows from MW §I.2 (1). -/
theorem discreteSeriesStandardKernel : DiscreteSeriesStandardKernelStatement :=
  ⟨discreteSeriesStandardKernelFor_of langlandsQuotientImage.1,
    discreteSeriesStandardKernelFor_of langlandsQuotientImage.2⟩

end Langlands.NormalizedIntertwining.Archimedean
