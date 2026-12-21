import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange

universe m v j y x k d

/-- The restriction of an extension to a finite-order element, multiplied
by the character of that element. One can use the product of the two
groups when the element and the character have different domains. -/
structure FinitePairedAction {V : Type v} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) where
  W : Type k
  [group : Group W]
  a : W
  finite : IsOfFinOrder a
  act : Representation ℂ W V
  pair : W →* ℂˣ
  value : A = (pair a : ℂ) • act a

/-- Rescale a full character identity with a positive source multiplier.
Finite order on one occurrence and a fixed functional after rescaling
then force the original index equation and equality of all the operators. -/
def PositivePairingStatement : Prop :=
  ∀ {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    {J : Type j} [Fintype J] {V : J → Type v} [∀ a, AddCommGroup (V a)]
    [∀ a, Module ℂ (V a)] (ρ : ∀ a, Representation ℂ M (V a))
    (hρ : ∀ a, IsAdmissible (ρ a)) (θ : M ≃* M) (A : ∀ a, Extension θ (ρ a))
    {Y : Type y} [TopologicalSpace Y] {Ξ : Type x}
    (F : Ξ → Distribution M) (D : Ξ → Distribution Y) (T : Distribution Y),
    (∀ f g, (∀ ξ, F ξ f = D ξ g) →
      ∑ a, twistedDistribution μ (ρ a) (hρ a) (A a).toLinearMap f = T g) →
    ∀ (s t : ℕ) (u : ℝ), 0 < s → 0 < t → 0 < u →
    let c := u * t / s
    ∃ (B : ∀ a, Extension θ (ρ a)) (F' : Ξ → Distribution M) (v : ℂ),
      (∀ a, (B a).toLinearMap = (c : ℂ)⁻¹ • (A a).toLinearMap) ∧
      (∀ ξ f, F' ξ f = (c : ℂ)⁻¹ * F ξ f) ∧
      (∀ ξ f z, F ξ f = (u : ℂ) * z → F' ξ f = v * z) ∧
      v * t = (s : ℂ) ∧
      (∀ f g, (∀ ξ, F' ξ f = D ξ g) →
        ∑ a, twistedDistribution μ (ρ a) (hρ a) (B a).toLinearMap f = T g) ∧
      ∀ a, FinitePairedAction.{v,k} (A a).toLinearMap →
      ∀ {X : Type d} [AddCommGroup X] [Module ℂ X] (i : X →ₗ[ℂ] V a)
        (C : Module.End ℂ X) (ω : Module.Dual ℂ X),
        Function.Injective i → (∀ z, i (C z) = B a (i z)) → ω ≠ 0 → (∀ z, ω (C z) = ω z) →
        (u : ℂ) * t = (s : ℂ) ∧ (∀ b, (B b).toLinearMap = (A b).toLinearMap) ∧ F' = F

end Langlands.Endoscopy.Tempered
