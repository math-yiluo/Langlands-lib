import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement
import Langlands.Representation.Character.WeightedTest

/-! # Naturality on the identity component of a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical

universe m v j

/-- The paired operators commute with every map between restrictions, including
maps between the restrictions of distinct full representations. -/
def NaturalOn {M : Type m} [Group M] (H : Subgroup M)
    {J : Type j} {V : J → Type v} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
    (π : ∀ b, Representation ℂ M (V b)) {θ : M ≃* M} (A : ∀ b, Extension θ (π b)) : Prop :=
  ∀ b c (p : V b →ₗ[ℂ] V c), (∀ g ∈ H, ∀ x, p (π b g x) = π c g (p x)) →
    p ∘ₗ (A b).toLinearMap = (A c).toLinearMap ∘ₗ p

/-- For a family closed under the component character, invariance of the full
twisted character sum under weighting tests by that character implies naturality
on restriction. The component character may be trivial. -/
def LeviNaturalityStatement : Prop :=
  ∀ {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    (H : Subgroup M) (χ : M →* ℂˣ) (hloc : IsLocallyConstant fun g => (χ g : ℂ)),
    (∀ g, (χ g : ℂ) = if g ∈ H then 1 else -1) →
    ∀ (θ : M ≃* M), Continuous θ → (∃ n : ℕ, 0 < n ∧ ∀ g, (⇑θ)^[n] g = g) →
    (∀ g, χ (θ g) = χ g) →
    ∀ {J : Type j} [Fintype J] {V : J → Type v} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℂ (V b)] (π : ∀ b, Representation ℂ M (V b))
    (ha : ∀ b, IsAdmissible (π b)), (∀ b, (π b).IsIrreducible) →
    (Pairwise fun b c => ¬ Nonempty ((π b).Equiv (π c))) →
    ∀ (δ : Equiv.Perm J), (∀ b, Nonempty ((π b).Equiv (twist χ (π (δ b))))) →
    ∀ (A : ∀ b, Extension θ (π b)),
    (∀ f, extensionCharacter μ π ha (fun _ => 1) A f =
      extensionCharacter μ π ha (fun _ => 1) A (Character.weightedTest χ hloc f)) →
    NaturalOn H π A

end Langlands.Endoscopy.Tempered
