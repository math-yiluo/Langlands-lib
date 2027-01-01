import Langlands.Endoscopy.Generic.ChartLocalization
import Langlands.Endoscopy.Generic.PrincipalDetection
import Langlands.Endoscopy.Generic.PrincipalDescent

/-! # Bounded matches from one transfer and simultaneous contraction -/

namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Tempered Filter
open scoped _root_.Topology
universe g h y i j f

/-- Localize one transfer and contract the matched pair. The target rows
already incorporate the projection. Their common rescaling with the source
rows is required independently of the target chart test. -/
def PrincipalContractionStatement : Prop :=
  ∀ {G : Type g} [TopologicalSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [T2Space Y] [IsModuleTopology F Y]
    (e : OpenPartialHomeomorph Y H) (V W : Set H) (d : ℕ) (t : ℕ → Fˣ)
    {J : Type j} (B : RegularChart H Y J) (π : Module.End ℂ (SchwartzBruhat H))
    {I : Type i} (T : I → Distribution G) (Z : I → Distribution H)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (D : Distribution G) (f₀ : SchwartzBruhat G) (u : ℕ → SchwartzBruhat G) (a : ℂ),
    IsOpen V → V ⊆ e.target → IsClopen W → (∀ x ∈ W, ∃ k : H, k * x * k⁻¹ ∈ V) →
    (∀ i, (Z i).IsConjugationInvariant) → (∀ i, (Z i).support ⊆ W ∨ (Z i).support ⊆ Wᶜ) →
    (∀ i, (Z i).support ⊆ Wᶜ → T i f₀ = 0) →
    (∃ h, ∀ i, T i f₀ = Z i h) → (∀ f h, (∀ i, T i f = Z i h) → M f (π h)) →
    (∀ y, ∀ᶠ n in atTop, InChart e (regularDilation d (t n) y) (B.chart n y)) →
    (∃ᶠ n in atTop, ∀ i, ∃ (j : I) (c : ℂ), T i (u n) = c * T j f₀ ∧
      ∀ y b b', InChart e y b → Function.support b ⊆ V →
        InChart e (regularDilation d (t n) y) b' → Z i b' = c * Z j b) →
    Tendsto (fun n => D (u n)) atTop (𝓝 a) → a ≠ 0 → (B.projected π).Detects M D

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.PrincipalContractionStatement
