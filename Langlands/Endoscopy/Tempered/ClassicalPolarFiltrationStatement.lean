import Langlands.Endoscopy.Tempered.GermFiltrationStatement
import Langlands.Endoscopy.Tempered.SplitFiltrationStatement
import Langlands.Endoscopy.Generic.EvenFiltration
import Langlands.Endoscopy.Generic.UnitaryFiltration

/-! # Polar filtrations at the pinned classical nilpotents -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Whittaker

open SplitBC in
/-- One representative in the torus orbit of the opposite simple sum works
for every exponential chart and both Haar choices. -/
def SplitPolarFiltration : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ) (ψ : UnitaryAdditiveCharacter F),
    let G := points b n F
    let Y := lieSpace b n F
    letI := adjointAction b n F
    ∀ [IsModuleTopology F Y], ∃ x : Y, IsNilpotent x.val ∧
      (∃ g : G, g ∈ torus b n F ∧
        x.val = g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val) ∧
      ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
        [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        [MeasurableSpace Y] [BorelSpace Y] (dY : AdditiveHaarMeasure Y)
        (e : OpenPartialHomeomorph Y G) (D : Module.End F Y),
        0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (e y).val.val = NormedSpace.exp y.val) →
        (∀ y, (D y).val = x.val * y.val - y.val * x.val) →
        Module.finrank F (LinearMap.range D) = 2 * n ^ 2 ∧
        PolarFiltration.{0,0} μ (unipotent b n F) (whittaker b n ψ.complex) ψ (lieTrace b n F) dY e x D

open EvenOrthogonal EvenShift in
/-- The half-shift for the scaled even orthogonal character. -/
def EvenPolarFiltration : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ) (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
    let G := evenPoints m d
    let Y := lieSpace m d
    letI := evenLinearAdjoint m d
    ∀ [IsModuleTopology F Y] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      [MeasurableSpace Y] [BorelSpace Y] (dY : AdditiveHaarMeasure Y)
      (e : OpenPartialHomeomorph Y G) (x : Y) (D : Module.End F Y),
      0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (e y).val.val = NormedSpace.exp y.val) →
      x.val = (2 : F)⁻¹ • shift m F → (∀ y, (D y).val = x.val * y.val - y.val * x.val) →
      IsNilpotent x.val ∧ Module.finrank F (LinearMap.range D) = 2*m*(m+1) ∧
      PolarFiltration.{0,0} μ (evenUnipotent m d) (evenWhittaker m d ψ c) ψ
        ((c : F) • lieTrace m d) dY e x D

open UnitaryRegular QuasiSplitUnitary TraceCartan GeneralLinear in
/-- The opposite shift for the scaled unitary character. -/
def UnitaryPolarFiltration : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ)
    (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
    letI := LocalGalois.localNormedField F
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    letI := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    letI : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
    let G := groupOf (conjugation a) (n+1)
    let Y := lieSpace a (n+1)
    letI := unitaryLinearAdjoint a (n+1)
    ∀ [IsModuleTopology F Y] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      [MeasurableSpace Y] [BorelSpace Y] (dY : AdditiveHaarMeasure Y)
      (e : OpenPartialHomeomorph Y G) (x : Y) (D : Module.End F Y),
      0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (e y).val.val = NormedSpace.exp y.val) →
      x.val = opposite n (Extension a) → (∀ y, (D y).val = x.val * y.val - y.val * x.val) →
      IsNilpotent x.val ∧ Module.finrank F (LinearMap.range D) = (n+1)*n ∧
      PolarFiltration.{0,0} μ ((upperUnipotent (n+1) (Extension a)).subgroupOf G)
        (unitaryWhittaker (conjugation a) n ψ c) ψ ((c : F) • lieTrace a (n+1)) dY e x D

/-- Classical realizations of the local filtration input of the matrix germ criterion. -/
def ClassicalPolarFiltrationStatement : Prop :=
  SplitPolarFiltration ∧ EvenPolarFiltration ∧ UnitaryPolarFiltration

end Langlands.Endoscopy.Tempered
