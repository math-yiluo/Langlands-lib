import Langlands.Endoscopy.Generic.CompactFiber

/-! # The compact twisted push with a split finite phase -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Hecke.TestFunction

universe g h r s

/-- The fixed-group test pushes to the translated ambient compact type with
mass `√δ / √τ` when the twisting phase factors through the indicated pairing. -/
def SplitPhaseStatement : Prop :=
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
    (p : J →* R × S) (χ : R →* (S →* ℂˣ)),
    IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P →
    Continuous θ → (∀ m, θ (ι m) = ι m) → IsCompact (J : Set G) →
    (c.K : Set H) ⊆ V → (∀ m, ι m ∈ J ↔ m ∈ c.K) →
    μ.real (C.K : Set G) = δ * μ.real (J : Set G) →
    Function.Surjective p → Function.Injective χ → 0 < δ → (Fintype.card R : ℝ) ^ 2 * δ = τ →
    (∀ (g : J) (m : c.K), ∃ k : C.K,
      k.val = (a * g.val) * ι m * (a * g.val)⁻¹ ∧ C.η k = c.η m) →
    (∀ g : J, ∃ k : C.K, k.val = (a * g.val) * (θ (a * g.val))⁻¹ ∧
      (C.η k)⁻¹ = χ (p g).1 (p g).2) →
    let d := Real.sqrt τ / Real.sqrt δ
    0 < d ∧ ∃ v : SchwartzBruhat G,
      (d : ℂ) * Distribution.ofMeasure μ v = 1 ∧
      P v c.f = pullback (twistedTranslation θ a) C.f

end Langlands.Endoscopy.Generic
