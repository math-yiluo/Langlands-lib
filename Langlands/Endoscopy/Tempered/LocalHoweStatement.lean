import Langlands.Endoscopy.Tempered.HoweGermStatement

/-! # A criterion for character expansion from local Fourier data -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  HarmonicAnalysis.Distribution

universe g i v o k

/-- Eventual invariance on compact sets of acting elements and at each fixed
translation level. The threshold may vary with the compact set and level. -/
def LatticeInvariance (G : Type g) [Group G] [TopologicalSpace G]
    {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (R : ℕ → Distribution Y) : Prop :=
  ∀ K : Set G, IsCompact K → ∀ L : AddSubgroup Y, IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    ∀ᶠ n in atTop, ∀ g ∈ K, ∀ f ∈ latticeInvariantTests L,
      pushforward (Homeomorph.smul g) (R n) f = R n f

/-- Pointwise concentration on the cone and eventual finite-dimensional
restriction at one level, which may depend on the sequence. -/
def LocalHoweBounds {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    (N : Set Y) (R : ℕ → Distribution Y) : Prop :=
  (∀ f : SchwartzBruhat Y, (∀ x ∈ N, f x = 0) → ∀ᶠ n in atTop, R n f = 0) ∧
    ∃ L : AddSubgroup Y, IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
      ∃ W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)), FiniteDimensional ℂ W ∧
        ∀ᶠ n in atTop, (R n).comp (latticeInvariantTests L).subtype ∈ W

/-- A local expansion from the bounds for Fourier extensions of the characters.
The chart need only respect conjugation on overlaps. -/
def LocalHoweStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I) {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,0,o,k} I Y O) (e : OpenPartialHomeomorph Y G)
    (N : Set Y) (t : ℕ → Fˣ),
    letI := t2Space_of_finiteDimensional F Y
    let T := pairingFourierSB ψ hs hn dY
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) → 0 ∈ e.source →
    (∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹) →
    (∀ (g : G) x y, β (g • x) (g • y) = β x y) →
    (∀ g : G, MeasurePreserving (Homeomorph.smul g) dY.measure dY.measure) →
    D.FiniteCone G N → (∀ a, SquareHomogeneous F (D.regular a) D.dim) →
    (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)) →
    (∀ i (Q : Distribution Y),
      (∀ (φ : SchwartzBruhat Y) b, InChart e φ b →
        Character.distribution μ (π.rep i) (π.adm i) b = Q (T φ)) →
      let R n := dilateDistribution (t n ^ 2) Q
      LatticeInvariance G R → LocalHoweBounds N R) →
    ∃ c c', (D.withCoefficients c c').AtOne μ π e T

end Langlands.Endoscopy.Tempered
