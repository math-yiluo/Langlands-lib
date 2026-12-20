import Langlands.Endoscopy.Generic.CompactApproximation
import Langlands.Endoscopy.Generic.Component
import Langlands.Endoscopy.Tempered.LatticeTestStatement
import Langlands.Endoscopy.Tempered.OrbitCellStatement

/-! # Regular germ coefficient and the ordinary Whittaker model -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker
open Langlands.Endoscopy.Generic (CompactType indicator)

universe g i v y o k f r

/-- A character expansion on all tests small enough for the given occurrence. -/
def CharacterGerm.AtOne
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I)
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,y,o,k} I Y O) (e : OpenPartialHomeomorph Y G)
    (T : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y) : Prop :=
  ∀ a, ∃ V ∈ 𝓝 (0 : Y), ∀ (φ : SchwartzBruhat Y) b, Function.support φ ⊆ V →
    InChart e φ b → Character.distribution μ (π.rep a) (π.adm a) b =
      (∑ r, D.coeff a r * D.regular r (T φ)) + ∑ j, D.lowerCoeff a j * D.lower j (T φ)

/-- Geometric and compact subgroup data for a single regular orbit.
The compact types, their stability, and the comparison after conjugation
are independent of the representation under consideration. -/
def WhittakerLattices {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (U : Subgroup G) (χ : U →* ℂˣ)
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [MulAction G Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y) (e : OpenPartialHomeomorph Y G)
    (x : Y) (D : Distribution Y) (d : ℕ) : Prop :=
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  ∃ (C : ℕ → CompactType μ) (L : AddSubgroup Y) (t : ℕ → Fˣ),
    Generic.CompactType.Approximates C U χ ∧ Generic.CompactType.Stable C ∧
    IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧ Tendsto (fun n => (t n : F)) atTop (𝓝 0) ∧
    OrbitPatch G x D d (fun n => dilationRadius (t n))
      (fun n => {y : Y | y - x ∈ scaledSubgroup (hB.annihilator (L : Set Y)) (t n)}) ∧
    ∀ᶠ n in atTop, ∃ a : G,
      let Lₙ := scaledSubgroup L (t n)
      CommonPhase.{g,y,r} e Lₙ
        (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph a) (C n).f)
        (fun y => (dY.measure.real (Lₙ : Set Y) : ℂ)⁻¹ *
          pairingCharacter ψ β (-((t n ^ 2)⁻¹ • x)) y)

/-- Regular coefficient of the ordinary character for a family with
Whittaker multiplicity at most one. -/
def OrdinaryCoefficientStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant] [MulAction G Y]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I) {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,y,o,k} I Y O) (e : OpenPartialHomeomorph Y G)
    (r₀ : O) (x : Y) (U : Subgroup G) (χ : U →* ℂˣ),
    letI := t2Space_of_finiteDimensional F Y
    0 ∈ e.source → e 0 = 1 →
    D.AtOne μ π e (pairingFourierSB ψ hs hn dY) →
    (∀ r, SquareHomogeneous F (D.regular r) D.dim) →
    (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)) →
    (∀ r, r ≠ r₀ → x ∉ (D.regular r).support) → (∀ j, x ∉ (D.lower j).support) →
    WhittakerLattices.{g,y,f,r} μ U χ ψ hs hn dY e x (D.regular r₀) D.dim →
    (∀ a, ∀ Ω ℓ : functionals U χ (π.rep a), Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) →
    ∀ a, D.coeff a r₀ = indicator (Nontrivial (functionals U χ (π.rep a)))

end Langlands.Endoscopy.Tempered
