import Langlands.Stabilization.Local.WeightedReal.OrbitalDetection
import Langlands.Stabilization.Local.WeightedReal.OrbitalPositivityProof
import Mathlib.Geometry.Manifold.BumpFunction

/-! # Proof of detection of orbital integrals by smooth tests near the point -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration Langlands.Analysis
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped Topology Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- A smooth bump function at `p`, as a complex test. -/
def bumpTest {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type v} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) X] {p : X}
    (b : SmoothBumpFunction 𝓘(ℝ, E) p) :
    ManifoldTestFunction 𝓘(ℝ, E) X :=
  ⟨fun x => ((b x : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero⟩

/-- Detection of orbital integrals by smooth tests near the point. -/
theorem manifoldOrbitalDetection (E : Type w) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) X]
    (B : TwistedSpace G X) (p : X)
    {H : Subgroup G} (h : H ≤ B.centralizer p) {dg : Measure G} (m : OrbitMeasure dg H)
    (ω : G →* ℂˣ) : ManifoldOrbitalDetectionStatement E B p h m ω := by
  intro hB hωc hlc hZ hint U hU
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨W, hW, hpos⟩ := orbitalPositivity B p h m ω hB hωc hlc hZ
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.1
    (Filter.inter_mem hU hW)
  have hsupp : Function.support ((bumpTest b : ManifoldTestFunction 𝓘(ℝ, E) X) : X → ℂ) ⊆
      U ∩ W := by
    intro x hx
    refine hb (subset_closure ?_)
    intro h0
    apply hx
    change ((b x : ℝ) : ℂ) = 0
    rw [h0, Complex.ofReal_zero]
  refine ⟨bumpTest b, hsupp.trans Set.inter_subset_left, ?_⟩
  have hre := hpos (bumpTest b : X → ℂ)
    (Complex.continuous_ofReal.comp b.continuous)
    (fun q => ⟨Complex.ofReal_im _, by
      change 0 ≤ ((b q : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      exact b.nonneg⟩)
    (hsupp.trans Set.inter_subset_right)
    (by
      change ((b p : ℝ) : ℂ) ≠ 0
      rw [b.eq_one, Complex.ofReal_one]
      exact one_ne_zero)
    (hint (bumpTest b))
  intro h0
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl _ hre

end Langlands.Stabilization.Local.WeightedReal
