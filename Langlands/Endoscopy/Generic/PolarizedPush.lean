import Langlands.Endoscopy.Generic.SplitPhase
import Langlands.Endoscopy.Generic.CompactStabilityStatement
import Mathlib.GroupTheory.Commutator.Basic

/-! # A compact twisted push from commutators and intertwining -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped commutatorElement
open HarmonicAnalysis MeasureTheory Hecke.TestFunction

universe g h r s

/-- Polarization of the twisted defect gives the compact push formula
when the inverse character is trivial on both axes, kills double commutators,
and its compact intertwiners project trivially to the first factor. -/
def PolarizedPushStatement : Prop :=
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
    (p : J →* R × S),
    IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P →
    Continuous θ → (∀ m, θ (ι m) = ι m) → IsCompact (J : Set G) →
    (c.K : Set H) ⊆ V → (∀ m, ι m ∈ J ↔ m ∈ c.K) →
    μ.real (C.K : Set G) = δ * μ.real (J : Set G) →
    Function.Surjective p → 0 < δ → (Fintype.card R : ℝ) ^ 2 * δ = τ →
    (∀ (g : J) (m : c.K), ∃ k : C.K,
      k.val = (a * g.val) * ι m * (a * g.val)⁻¹ ∧ C.η k = c.η m) →
    (∀ g : J, ∃ k : C.K, k.val = (a * g.val) * (θ (a * g.val))⁻¹ ∧
      ((p g).1 = 1 ∨ (p g).2 = 1 → C.η k = 1)) →
    (∀ (g h : J) (k l : C.K),
      l.val = ⁅a * g.val * a⁻¹, ⁅a * h.val * a⁻¹, k.val⁆⁆ → C.η l = 1) →
    (∀ g : J, C.Intertwines (a * g.val * a⁻¹) → (p g).1 = 1) →
    let d := Real.sqrt τ / Real.sqrt δ
    0 < d ∧ ∃ v : SchwartzBruhat G,
      (d : ℂ) * Distribution.ofMeasure μ v = 1 ∧
      P v c.f = pullback (twistedTranslation θ a) C.f

end Langlands.Endoscopy.Generic
