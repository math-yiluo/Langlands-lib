import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.Representation.Smooth.Schur.Proof

/-! # Detecting paired extensions by the defining twisted character identity -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange
universe m v j

/-- The operator on the original space, written in the forward direction
`A (π g x) = π (θ g) (A x)`. The inverse pullback acts on the source in §1.7. -/
abbrev Extension {M : Type m} [Group M] (θ : M ≃* M)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V) :=
  π.Equiv (π.comp θ.toMonoidHom)

/-- Sum over fixed isomorphism classes. Each coefficient is the total weight of
its occurrences. The component factor normalizing the operator is included in `A`. -/
def extensionCharacter {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    {J : Type j} [Fintype J] {V : J → Type v} [∀ a, AddCommGroup (V a)]
    [∀ a, Module ℂ (V a)] (π : ∀ a, Representation ℂ M (V a))
    (ha : ∀ a, IsAdmissible (π a)) (c : J → ℂ) {θ : M ≃* M}
    (A : ∀ a, Extension θ (π a)) : Distribution M :=
  ∑ a, c a • twistedDistribution μ (π a) (ha a) (A a).toLinearMap

/-- Two families of paired extensions giving the same transferred values on a
spanning set agree class by class wherever the total weight is nonzero. -/
def ExtensionDeterminationStatement : Prop :=
  ∀ {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    (θ : M ≃* M), Continuous θ → (∃ n : ℕ, 0 < n ∧ ∀ g, (⇑θ)^[n] g = g) →
    ∀ {J : Type j} [Fintype J] {V : J → Type v} [∀ a, AddCommGroup (V a)]
    [∀ a, Module ℂ (V a)] (π : ∀ a, Representation ℂ M (V a))
    (ha : ∀ a, IsAdmissible (π a)), (∀ a, (π a).IsIrreducible) →
    (Pairwise fun a b => ¬ Nonempty ((π a).Equiv (π b))) →
    ∀ (c : J → ℂ) (A B : ∀ a, Extension θ (π a)) (S : Set (SchwartzBruhat M)),
    Submodule.span ℂ S = ⊤ →
    (∀ f ∈ S, extensionCharacter μ π ha c A f = extensionCharacter μ π ha c B f) →
    ∀ a, c a ≠ 0 → A a = B a

end Langlands.Endoscopy.Tempered
