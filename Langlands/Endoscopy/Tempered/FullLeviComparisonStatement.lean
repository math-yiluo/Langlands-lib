import Langlands.Endoscopy.Tempered.LeviOccurrenceDescentStatement

/-! # Comparison of full Levi sums and their connected normalizations -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical

universe m h v x b j k t y a z

/-- The normalization factor for a pair of connected tests whose extensions
match after scaling the target test. Both component indices are explicit.
The converse uses a spanning family of matched connected source tests. -/
def FullLeviComparisonStatement : Prop :=
  ∀ {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    (H : Subgroup M) (hH : IsOpen (H : Set M)) [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (χ : M →* ℂˣ) (hloc : IsLocallyConstant fun g => (χ g : ℂ)),
    (∀ g, (χ g : ℂ) = if g ∈ H then 1 else -1) →
    ∀ (θ : M ≃* M), Continuous θ → (∃ n : ℕ, 0 < n ∧ ∀ g, (⇑θ)^[n] g = g) →
    (∀ g, χ (θ g) = χ g) →
    ∀ {B : Type b} [Fintype B] {W : B → Type v} [∀ c, AddCommGroup (W c)]
      [∀ c, Module ℂ (W c)] (τ : ∀ c, Representation ℂ M (W c))
      (ha : ∀ c, IsAdmissible (τ c)), (∀ c, (τ c).IsIrreducible) →
      (Pairwise fun c d => ¬ Nonempty ((τ c).Equiv (τ d))) →
    ∀ (δ : Equiv.Perm B), (∀ c, Nonempty ((τ c).Equiv (twist χ (τ (δ c))))) →
    ∀ (A : ∀ c, Extension θ (τ c)) {Y : Type y} [TopologicalSpace Y]
      (T : Distribution Y) (Full : SchwartzBruhat M → SchwartzBruhat Y → Prop),
    (∀ f g, Full f g →
      ∑ c, twistedDistribution μ (τ c) (ha c) (A c).toLinearMap f = T g) →
    (∀ f, ∃ g, Full f g ∧ Full (Character.weightedTest χ hloc f) g) →
    ∀ {L : Type h} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
      [LocallyCompactSpace L] [TotallyDisconnectedSpace L] [MeasurableSpace L] [BorelSpace L]
      (ν : Measure L) [ν.IsHaarMeasure] (α : L ≃ₜ* H) (w : L ≃ₜ* L),
    ν.map α = μ.comap ((↑) : H → M) →
    (∀ l, θ (α l : M) = (α (w l) : M)) →
    let R : ∀ c, Representation ℂ L (W c) :=
      fun c => ((τ c).comp H.subtype).comp α.toMonoidHom
    ∀ (S : ∀ c, Splitting.{h,v,v,k} (R c)) {J : Type j} {V : J → Type x}
      [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (π : ∀ d, Representation ℂ L (V d)) (hπ : ∀ d, IsAdmissible (π d))
      {K : B → Type t} [∀ c, Fintype (K c)] (tag : ∀ c, K c → J)
      (e : ∀ c, K c ≃ (S c).I),
    (∀ d, ∃ c i, tag c i = d) →
    (∀ c i, Nonempty (((S c).rep (e c i)).Equiv (π (tag c i)))) →
    ∀ {X : Type a} {Z : Type z} (pull : X → SchwartzBruhat L) (extend : Z → SchwartzBruhat Y)
      (Match : X → Z → Prop) (u : ℂ) (s t : ℕ), 0 < s → 0 < t →
    (∀ f g, Match f g → Full (cosetTest H hH 1
      (Hecke.TestFunction.pullback α.symm.toHomeomorph (pull f))) (u • extend g)) →
    ∃ C : ∀ d, Representation.Equiv ((π d).comp w.symm.toMonoidHom) (π d),
      (∀ d c (p : (π d).IntertwiningMap (R c)) x, p (C d x) = A c (p x)) ∧
      let Identity := fun r : ℂ => ∀ f g, Match f g →
        (s : ℂ)⁻¹ * ∑ c, ∑ i : K c,
          twistedDistribution ν (π (tag c i)) (hπ (tag c i)) (C (tag c i)).toLinearMap
            (pull f) = r * ((t : ℂ)⁻¹ * T (extend g))
      Identity (u * t / s) ∧
        (Nonempty B → Submodule.span ℂ {φ | ∃ f g, Match f g ∧ pull f = φ} = ⊤ →
          (Identity 1 ↔ u * t = (s : ℂ)))

end Langlands.Endoscopy.Tempered
