import Langlands.Endoscopy.Generic.TwistedMixed
import Langlands.Endoscopy.Tempered.ConicSeparationStatement

/-! # Right translation of tests in twisted coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped _root_.Topology
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g u

/-- A test given in the twisted chart by an annihilator and a phase has
nontrivial translations from every conjugate of a small ambient chart. -/
def TwistedTranslationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (_dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [T2Space G] [DistribMulAction G Y]
    [SMulCommClass G F Y] [ContinuousConstSMul G Y]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] (χ : Y → Z) (p : Fˣ)
    (q e : OpenPartialHomeomorph Y G) (a : ℕ → Fˣ),
    Continuous χ → (∀ (g : G) y, χ (g • y) = χ y) →
    (∀ (g : G) y z, β (g • y) (g • z) = β y z) →
    MixedTranslation F q e →
    (∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹) →
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    Tendsto (fun n => (a n : F)) atTop (𝓝 0) →
    ∀ (C : Set Y), IsCompact C → Disjoint C (χ ⁻¹' {χ 0}) →
    ∀ (M W : AddSubgroup Y), IsOpen (M : Set Y) → IsCompact (M : Set Y) →
      IsOpen (W : Set Y) → IsCompact (W : Set Y) → (W : Set Y) ⊆ e.source →
    let L := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator (M : Set Y)
    ∀ᶠ n in atTop, ∀ (h : ℕ) (x : Y), (∀ y ∈ M, p ^ h • (x + y) ∈ C) →
      ∀ (b : SchwartzBruhat G) (d : ℂ), Function.support b ⊆ q.target →
      (∀ y ∈ q.source, b (q y) = (L : Set Y).indicator
        (fun v => pairingCharacter ψ β v x * d) ((a n)⁻¹ • y)) →
      ∀ g : G, ∃ w ∈ W, ∃ r : ℂ, r ≠ 1 ∧
        ∀ j : G, b (j * (g * e w * g⁻¹)) = r * b j

end Langlands.Endoscopy.Generic
