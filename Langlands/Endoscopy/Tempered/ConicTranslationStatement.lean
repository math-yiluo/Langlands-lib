import Langlands.Endoscopy.Tempered.MixedChartStatement
import Langlands.Endoscopy.Tempered.ShellDescentStatement

/-! # Fourier tests with nontrivial right translations -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g u

/-- The dilated coset test has an inverse Fourier test up to a nonzero
constant. Its transport has a nontrivial right translation character on
some element of every conjugate of a fixed chart neighborhood. -/
def ConicTranslationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [T2Space G] [DistribMulAction G Y]
    [SMulCommClass G F Y] [ContinuousConstSMul G Y]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] (χ : Y → Z) (p : Fˣ)
    (e : OpenPartialHomeomorph Y G) (a : ℕ → Fˣ),
    Continuous χ → (∀ (g : G) y, χ (g • y) = χ y) →
    (∀ (g : G) y z, β (g • y) (g • z) = β y z) →
    MixedChart F e →
    (∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹) →
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    Tendsto (fun n => (a n : F)) atTop (𝓝 0) →
    ∀ (C : Set Y), IsCompact C → Disjoint C (χ ⁻¹' {χ 0}) →
    ∀ (M W : AddSubgroup Y) (ho : IsOpen (M : Set Y)) (hc : IsCompact (M : Set Y)),
      IsOpen (W : Set Y) → IsCompact (W : Set Y) → (W : Set Y) ⊆ e.source →
    ∀ᶠ n in atTop, ∀ (h : ℕ) (x : Y), (∀ y ∈ M, p ^ h • (x + y) ∈ C) →
      ∃ (φ : SchwartzBruhat Y) (b : SchwartzBruhat G), InChart e φ b ∧
        (∃ c : ℂ, c ≠ 0 ∧ pairingFourierSB ψ hs hn dY φ =
          c • scalarDilation (a n)⁻¹ (latticeCosetTest M ho hc x)) ∧
        ∀ g : G, ∃ w ∈ W, ∃ r : ℂ, r ≠ 1 ∧
          ∀ j : G, b (j * (g * e w * g⁻¹)) = r * b j

end Langlands.Endoscopy.Tempered
