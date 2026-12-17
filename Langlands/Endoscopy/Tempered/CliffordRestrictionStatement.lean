import Langlands.BaseChange.TwistedCharacter.Exactness
import Mathlib.RepresentationTheory.Irreducible

/-! # Restriction to the identity component of an even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange

universe g v w i

/-- The inclusion and its translate identify the two copies of the connected
space with the full space. The second copy carries the conjugate action. -/
def ConjugatePieces {G : Type g} [Group G] (H : Subgroup G) (ε : G)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    {W : Type w} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (j : σ.IntertwiningMap (ρ.comp H.subtype)) : Prop :=
  Function.Bijective (j.toLinearMap.coprod (ρ ε ∘ₗ j.toLinearMap))

/-- Average a test over the identity and the chosen outer involution. -/
def outerAverage {H : Type g} [Group H] [TopologicalSpace H]
    (c : H ≃ₜ* H) (f : SchwartzBruhat H) : SchwartzBruhat H :=
  (2 : ℂ)⁻¹ • (f + Hecke.TestFunction.pullback c.symm.toHomeomorph f)

/-- Two restriction formulas on the subgroup, one for an operator preserving
the connected piece and one for an entire determinant-twist fibre. -/
def CliffordRestrictionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (H : Subgroup G)
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] (ε : G) (c : H ≃ₜ* H),
    ε ∉ H → ε * ε = 1 → (∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h) →
    (∀ h : H, (h : G) * ε = ε * (c h : G)) → MeasurePreserving c ν ν →
    ∀ {W : Type w} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
      (hσ : IsAdmissible σ),
    (∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (hρ : IsAdmissible (ρ.comp H.subtype))
      (j : σ.IntertwiningMap (ρ.comp H.subtype)), ConjugatePieces H ε ρ σ j →
      ∀ (T : Module.End ℂ V) (S : Module.End ℂ W), (∀ v, T (ρ ε v) = ρ ε (T v)) →
        T ∘ₗ j.toLinearMap = j.toLinearMap ∘ₗ S → ∀ f : SchwartzBruhat H,
        twistedDistribution ν (ρ.comp H.subtype) hρ T f =
          2 * twistedDistribution ν σ hσ S (outerAverage c f)) ∧
    (σ.IsIrreducible → ∀ {I : Type i} [Fintype I] [Nonempty I]
      {V : I → Type v} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
      (π : ∀ a, Representation ℂ G (V a))
      (hπ : ∀ a, IsAdmissible ((π a).comp H.subtype)),
      (∀ a, (π a).IsIrreducible) → (∀ a b, Nonempty ((π a).Equiv (π b)) → a = b) →
      (∀ a, ∃ j : σ.IntertwiningMap ((π a).comp H.subtype), j ≠ 0) →
      (∀ a, ∃ b, ∃ e : Representation.Equiv ((π a).comp H.subtype) ((π b).comp H.subtype),
        ∀ v, e (π a ε v) = -π b ε (e v)) →
      ∀ f : SchwartzBruhat H,
        ∑ a, Character.distribution ν ((π a).comp H.subtype) (hπ a) f =
          2 * Character.distribution ν σ hσ (outerAverage c f))

end Langlands.Endoscopy.Tempered
