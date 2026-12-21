import Langlands.Endoscopy.Generic.PolarizedPush

/-! # Twisted push from two subgroup factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped commutatorElement
open HarmonicAnalysis MeasureTheory Hecke.TestFunction

universe g h r s

/-- For a factored type, lifts in the two factors give the axis phases.
Only the first factor needs an intertwining test. -/
def FactoredPushStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ τ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (J : OpenSubgroup G) (C : CompactType μ) (c : CompactType ν) (a : G)
    {R : Type r} [Group R] [Fintype R] {S : Type s} [Group S] [Fintype S]
    (p : J →* R × S) (U Q : Subgroup G) (χ : U →* ℂˣ),
    let x : J →* G := (MulAut.conj a).toMonoidHom.comp J.toSubgroup.subtype
    IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P →
    Continuous θ → Function.Involutive θ → θ a = a → (∀ m, θ (ι m) = ι m) →
    IsCompact (J : Set G) → (c.K : Set H) ⊆ V → (∀ m, ι m ∈ J ↔ m ∈ c.K) →
    μ.real (C.K : Set G) = δ * μ.real (J : Set G) →
    (∀ k : C.K, ∃ g : J, x g = k.val) → (∀ g : J, p g = 1 ↔ x g ∈ C.K) →
    (∀ g : J, x g * (θ (x g))⁻¹ ∈ C.K) →
    (∀ r, ∃ g : J, p g = (r,1) ∧ x g ∈ U) → (∀ s, ∃ g : J, p g = (1,s) ∧ x g ∈ Q) →
    0 < δ → (Fintype.card R : ℝ) ^ 2 * δ = τ →
    C.Factored U χ Q → (∀ u : U, ∃ v : U, v.val = θ u ∧ χ v = χ u) →
    (∀ q ∈ Q, θ q ∈ Q) → (∀ g : J, x g ∈ U → C.Intertwines (x g) → x g ∈ C.K) →
    (∀ m : c.K, ∃ k : C.K, k.val = a * ι m * a⁻¹ ∧ C.η k = c.η m) →
    (∀ (g : J) (m : c.K) (l : C.K), l.val = ⁅x g, a * ι m * a⁻¹⁆ → C.η l = 1) →
    (∀ (g h : J) (k l : C.K), l.val = ⁅x g, ⁅x h, k.val⁆⁆ → C.η l = 1) →
    let d := Real.sqrt τ / Real.sqrt δ
    C.Invariant θ ∧ 0 < d ∧ ∃ v : SchwartzBruhat G,
      (d : ℂ) * Distribution.ofMeasure μ v = 1 ∧
      P v c.f = pullback (twistedTranslation θ a) C.f

end Langlands.Endoscopy.Generic
