import Langlands.Endoscopy.SL2Family
import Langlands.Endoscopy.TateStrip
import Langlands.HarmonicAnalysis.PadicLatticeTopology
import Langlands.Representation.Hecke.TestFunction
import Mathlib.Analysis.Meromorphic.Basic

/-! # Removing the Euler factor from the SL₂ intertwiner -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.SL2

universe u

/-- A map on functions induces the indicated morphism of principal series. -/
def RealizesIntertwiner {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
    [IsNonarchimedeanLocalField K] (χ : Quasicharacter K) (s : ℂ)
    (J : (G K → ℂ) → G K → ℂ) : Prop :=
  ∃ A : (principalSeries χ s).IntertwiningMap (principalSeries χ⁻¹ (-s)),
    ∀ v : Sections χ s, sectionValue (A v) = J (sectionValue v)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

/-- A translate of the integral-lattice test, equal to one at the identity. -/
def infinitySection (χ : @Quasicharacter F.Carrier _ T.topology)
    (s : ℂ) (g : G F.Carrier) : ℂ := by
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  let φ : SchwartzBruhat F.Carrier := Hecke.TestFunction.characteristic
    ⟨(T.isCompact_additiveLattice 0).isClosed, T.isOpen_additiveLattice 0⟩
    (T.isCompact_additiveLattice 0)
  exact test χ s φ (g * chart 0)

/-- The compact subtraction formula for `J/L`. -/
def regularizedJ (χ : @Quasicharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (s : ℂ) (f : G F.Carrier → ℂ) (g : G F.Carrier) : ℂ :=
  letI := T.topology
  letI := borel F.Carrier
  (lFactor T χ s)⁻¹ * (∫ x, f (chart x * g) - f g * infinitySection T χ s (chart x) ∂μ.measure) +
    f g * (χ (-1) : ℂ) * ∫ x in integralUnits T, characterExtension T χ x ∂μ.measure

/-- A meromorphic representative of the unnormalized intertwiner. -/
def continuedJ (χ : @Quasicharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (s : ℂ) (f : G F.Carrier → ℂ) : G F.Carrier → ℂ :=
  lFactor T χ s • regularizedJ T χ μ s f

/-- Agreement with the integral, holomorphy after removing `L`, and the
intertwining property in the actual induced models. -/
def ContinuationStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ (χ : Quasicharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier),
    (∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) →
    (∀ (s : ℂ) (f : G F.Carrier → ℂ), IsSection χ s f →
      (∀ g, (fun x => f (chart x * g) - f g * infinitySection T χ s (chart x)) ∈
        schwartzBruhatSubmodule F.Carrier) ∧
      (0 < s.re → lFactor T χ s ≠ 0 ∧
        (∀ g, Integrable (fun x => f (chart x * g)) μ.measure) ∧
        continuedJ T χ μ s f = intertwine μ f)) ∧
    (∀ s, RealizesIntertwiner χ s (regularizedJ T χ μ s)) ∧
    (∀ s, 0 < s.re → RealizesIntertwiner χ s (intertwine μ)) ∧
    ∀ f, IsFamily χ f →
      IsFamily χ⁻¹ (fun z => regularizedJ T χ μ (-z) (f (-z))) ∧
      ∀ g, MeromorphicOn (fun s => continuedJ T χ μ s (f s) g) Set.univ

end Langlands.Endoscopy.SL2
