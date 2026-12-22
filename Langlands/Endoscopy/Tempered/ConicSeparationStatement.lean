import Langlands.Endoscopy.Tempered.ShellDescentStatement
import Langlands.HarmonicAnalysis.Bicharacter.ProjectedAnnihilator

/-! # Separating normalized frequencies from conjugate lattices -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g u

/-- For each coset scaled into the compact set off the zero fiber, shorten
the dilation while keeping the center in a common compact set. Every
conjugate of a fixed small chart then admits a nontrivial phase. -/
def ConicSeparationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [DistribMulAction G Y] [SMulCommClass G F Y] [ContinuousConstSMul G Y]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] (χ : Y → Z) (p : Fˣ),
    Continuous χ → (∀ (g : G) y, χ (g • y) = χ y) →
    (∀ (g : G) y z, β (g • y) (g • z) = β y z) →
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    ∀ (C : Set Y), IsCompact C → Disjoint C (χ ⁻¹' {χ 0}) →
    ∀ (M W : AddSubgroup Y), IsOpen (M : Set Y) → IsCompact (M : Set Y) →
      IsOpen (W : Set Y) → IsCompact (W : Set Y) →
    let L := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator (M : Set Y)
    ∃ K : Set Y, IsCompact K ∧ ∃ V ∈ 𝓝 (0 : F),
      ∀ (h : ℕ) (x : Y), (∀ y ∈ M, p ^ h • (x + y) ∈ C) →
      ∃ m : ℕ, p ^ m • x ∈ K ∧ (∀ z ∈ L, p ^ m • z ∈ L) ∧
        ∀ s ∈ V, ∀ g : G, ∃ z ∈ L, g⁻¹ • (s • z) ∈ W ∧
          pairingCharacter ψ β z (p ^ m • x) ≠ 1

end Langlands.Endoscopy.Tempered
