import Langlands.Endoscopy.Tempered.RegularCoefficientStatement
import Langlands.HarmonicAnalysis.UnitConjugation.FourierDilationDensity
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Square dilations in the local character expansion -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter

universe g i v y o k f

/-- The group test is the transport of the Lie algebra test by a local chart,
extended by zero. Both tests are supported inside the chart. -/
def InChart {Y : Type y} {G : Type g} [TopologicalSpace Y] [TopologicalSpace G]
    (e : OpenPartialHomeomorph Y G) (φ : SchwartzBruhat Y) (b : SchwartzBruhat G) : Prop :=
  Function.support φ ⊆ e.source ∧ Function.support b ⊆ e.target ∧
    ∀ y ∈ e.source, b (e y) = φ y

/-- Coefficients and distributions of the germ, before taking square dilations. -/
structure CharacterGerm (I : Type i) (Y : Type y) [TopologicalSpace Y] (O : Type o) where
  K : Type k
  [finite : Fintype K]
  regular : O → Distribution Y
  lower : K → Distribution Y
  coeff : I → O → ℂ
  lowerCoeff : I → K → ℂ
  dim : ℕ
  lowerDim : K → ℕ
  smaller : ∀ b, lowerDim b < dim

attribute [instance] CharacterGerm.finite

section
variable {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : Type y} [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]

/-- The modulus of scalar multiplication on the base field, as a complex number. -/
def dilationRadius (t : Fˣ) : ℂ := ((distribHaarChar F t : ℝ) : ℂ)

/-- Square dilation with the regular homogeneity divided out. -/
def regularDilation (d : ℕ) (t : Fˣ) (φ : SchwartzBruhat Y) : SchwartzBruhat Y :=
  (dilationRadius t ^ d / (dilationRadius t ^ 2) ^ Module.finrank F Y) •
    scalarDilation (t ^ 2) φ

/-- Homogeneity of an orbital distribution of dimension `d`. -/
def SquareHomogeneous (F : Type f) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Module F Y] [IsModuleTopology F Y]
    (D : Distribution Y) (d : ℕ) : Prop :=
  ∀ (t : Fˣ) (φ : SchwartzBruhat Y),
    D (scalarDilation (t ^ 2) φ) = dilationRadius t ^ d * D φ

end

/-- Expansion obtained by evaluating a germ on a sequence of transported tests. -/
def CharacterGerm.onCharts {G : Type g} [TopologicalSpace G] {I : Type i}
    {Y : Type y} [TopologicalSpace Y] {O : Type o} (D : CharacterGerm.{i,y,o,k} I Y O)
    (T : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y) (r : ℕ → ℂ)
    (chart : ℕ → SchwartzBruhat Y → SchwartzBruhat G) : Expansion.{g,i,y,o,k} G I Y O where
  K := D.K
  regular := D.regular
  lower := D.lower
  coeff := D.coeff
  lowerCoeff := D.lowerCoeff
  gap b := D.dim - D.lowerDim b
  fourier := T
  radius := r
  chart := chart

/-- A local character expansion near zero and ordinary orbital homogeneity yield
an expansion on arbitrary tests in contracting charts. -/
def GermDilationStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I) {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,y,o,k} I Y O) (e : OpenPartialHomeomorph Y G)
    (t : ℕ → Fˣ),
    let T := pairingFourierSB ψ hs hn dY
    0 ∈ e.source → e 0 = 1 → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    (∀ r, SquareHomogeneous F (D.regular r) D.dim) →
    (∀ b, SquareHomogeneous F (D.lower b) (D.lowerDim b)) →
    (∀ a, ∃ U ∈ 𝓝 (0 : Y), ∀ (φ : SchwartzBruhat Y) b, Function.support φ ⊆ U → InChart e φ b →
      Character.distribution μ (π.rep a) (π.adm a) b =
        (∑ r, D.coeff a r * D.regular r (T φ)) +
          ∑ j, D.lowerCoeff a j * D.lower j (T φ)) →
    ∃ chart : ℕ → SchwartzBruhat Y → SchwartzBruhat G,
      (∀ φ, ∀ᶠ n in atTop, InChart e (regularDilation D.dim (t n) φ) (chart n φ)) ∧
      (∀ φ, ∀ V ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, Function.support (chart n φ) ⊆ V) ∧
      Expands μ π (D.onCharts T (fun n => dilationRadius (t n)) chart)

end Langlands.Endoscopy.Tempered
