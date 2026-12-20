import Langlands.Endoscopy.Tempered.HoweGermStatement

/-! # Eventual invariance of Fourier distributions from local charts -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  HarmonicAnalysis.Distribution

universe g

/-- Extend the inverse Fourier transform of an invariant distribution in
an equivariant chart. Its dilates become invariant on each fixed test
and uniformly on a lattice of translations for compact sets of group elements. -/
def ChartFourierStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    (e : OpenPartialHomeomorph Y G) (Θ : Distribution G),
    let T := pairingFourierSB ψ hs hn dY
    0 ∈ e.source → Θ.IsConjugationInvariant →
    (∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹) →
    (∀ (g : G) x y, β (g • x) (g • y) = β x y) →
    (∀ g : G, MeasurePreserving (Homeomorph.smul g) dY.measure dY.measure) →
    ∃ Q : Distribution Y,
      (∀ (φ : SchwartzBruhat Y) b, InChart e φ b → Θ b = Q (T φ)) ∧
      ∀ t : ℕ → Fˣ, Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
        let R n := dilateDistribution (t n) Q
        (∀ (g : G) (f : SchwartzBruhat Y),
          ∀ᶠ n in atTop, pushforward (Homeomorph.smul g) (R n) f = R n f) ∧
        ∀ K : Set G, IsCompact K → ∀ L : AddSubgroup Y, IsOpen (L : Set Y) → IsCompact (L : Set Y) →
          ∀ᶠ n in atTop, ∀ g ∈ K, ∀ f ∈ latticeInvariantTests L,
            pushforward (Homeomorph.smul g) (R n) f = R n f

end Langlands.Endoscopy.Tempered
