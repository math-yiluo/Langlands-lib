import Langlands.Endoscopy.Tempered.MixedChartStatement
import Langlands.Endoscopy.Tempered.ShellDescentStatement

/-! # Conic vanishing for a character near the identity -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g u v

/-- Every local Fourier extension of an irreducible admissible character
satisfies conic vanishing for the zero fiber of the invariant. -/
def ConicCharacterStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hπ : IsAdmissible π) [DistribMulAction G Y]
    [SMulCommClass G F Y] [ContinuousConstSMul G Y]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] (χ : Y → Z) (p : Fˣ)
    (e : OpenPartialHomeomorph Y G) (a : ℕ → Fˣ),
    Continuous χ → (∀ (g : G) y, χ (g • y) = χ y) →
    (∀ (g : G) y z, β (g • y) (g • z) = β y z) →
    MixedChart F e →
    (∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹) →
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    Tendsto (fun n => (a n : F)) atTop (𝓝 0) →
    π.IsIrreducible → ∀ Q : Distribution Y,
    (∀ (φ : SchwartzBruhat Y) b, InChart e φ b →
      Character.distribution μ π hπ b = Q (pairingFourierSB ψ hs hn dY φ)) →
    ConicVanishing p (χ ⁻¹' {χ 0}) (fun n => dilateDistribution (a n) Q)

end Langlands.Endoscopy.Tempered
