import Langlands.Endoscopy.LieTrace.ConicGermDensity

/-! # Finite restriction, descent and extension for Fourier germs -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Filter MeasureTheory LieAlgebra HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

namespace ConicGerm

/-- A property of transformations and multipliers holds for small inner
exponentials with multiplier one and for each triple action with some
multiplier of modulus one. -/
def InnerActions (F : Type) [Field F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
    [TopologicalSpace Y] (P : (Y → Y) → ℂ → Prop) : Prop :=
  (∀ᶠ x in 𝓝 (0 : Y), ∃ g : Y ≃ₗ⁅F⁆ Y,
    (∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y)) ∧
    P g 1) ∧
  ∀ h z w : Y, IsSl2Triple h z w → ∀ t : Fˣ, ∃ g : Y ≃ₗ⁅F⁆ Y,
    (∀ (y : Y) (m : ℤ), ⁅h,y⁆ = (m : F) • y → g y = ((t : F) ^ m) • y) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ P g c

/-- Eventual covariance on each level, uniform in the transformations
in `G`. Both tests must have the indicated period. -/
def LevelCovariance {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    (R : ℕ → Distribution Y) (G : Set ((Y → Y) × ℂ)) : Prop :=
  ∀ L : AddSubgroup Y, IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    ∀ᶠ n in atTop, ∀ u ∈ G, ∀ f ∈ latticeInvariantTests L, ∀ b ∈ latticeInvariantTests L,
      (∀ y, b y = f (u.1 y)) → R n b = u.2 * R n f

/-- The small exponentials use one uniform family. A triple action
may have its own threshold at each level. -/
def InnerLevels (F : Type) [Field F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
    [TopologicalSpace Y] (R : ℕ → Distribution Y) : Prop :=
  ∃ G : Set ((Y → Y) × ℂ), LevelCovariance R G ∧
    (∀ᶠ x in 𝓝 (0 : Y), ∃ g : Y ≃ₗ⁅F⁆ Y,
      (∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y)) ∧
      (⇑g, (1 : ℂ)) ∈ G) ∧
    ∀ h z w : Y, IsSl2Triple h z w → ∀ t : Fˣ, ∃ g : Y ≃ₗ⁅F⁆ Y,
      (∀ (y : Y) (m : ℤ), ⁅h,y⁆ = (m : F) • y → g y = ((t : F) ^ m) • y) ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ LevelCovariance R {(⇑g, c)}

/-- Representation on some open neighborhood by a globally integrable function. -/
def DensityAt {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (D : Distribution Y) (z : Y) : Prop :=
  ∃ U : Set Y, IsOpen U ∧ z ∈ U ∧ ∃ d : Y → ℂ, Integrable d μ ∧
    ∀ f : SchwartzBruhat Y, Function.support f ⊆ U → D f = ∫ y, f y * d y ∂μ

/-- The local criterion on a single algebra, for a fixed character. -/
def Criterion {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (ψ : UnitaryAdditiveCharacter F)
    (Y : Type) [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] : Prop :=
  ∀ {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y), HasCentralRadical F Y → β.lieInvariant Y →
    ∀ D : Distribution Y, InnerGerm F D →
    ConicTestVanishing (F := F) (pairingFourierSB ψ hs hn dY) (tripleCone Y) D →
    DensityAt dY.measure D 0

end ConicGerm
open ConicGerm

/-- Finite restriction at one level and pointwise concentration for sequences
with inner covariance and conic vanishing. -/
def ConicHoweStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
    [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [IsTopologicalAddGroup Y], HasCentralRadical F Y →
    ∀ t : Fˣ, Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0) →
    ∀ R : ℕ → Distribution Y, InnerLevels F R →
    Tempered.ConicVanishing (t ^ 2) (tripleCone Y) R →
    Tempered.LocalHoweBounds (tripleCone Y) R

/-- Descent from global symmetry and Fourier support to the local criterion
in smaller dimension. A nonzero centre allows descent at zero itself. -/
def ConicDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y),
    HasCentralRadical F Y → β.lieInvariant Y →
    (∀ (H : Type) [LieRing H] [LieAlgebra F H] [FiniteDimensional F H]
      [TopologicalSpace H] [IsModuleTopology F H] [IsTopologicalAddGroup H]
      [MeasurableSpace H] [BorelSpace H], Module.finrank F H < Module.finrank F Y →
      Criterion ψ H) →
    ∀ D : Distribution Y, InnerActions F (ScalesOn D Set.univ) →
    (∀ f : SchwartzBruhat Y, (∀ x ∈ tripleCone Y, f x = 0) →
      D (pairingFourierSB ψ hs hn dY f) = 0) →
    (center F Y ≠ ⊥ → DensityAt dY.measure D 0) ∧
      (center F Y = ⊥ → ∀ x ∉ tripleCone Y, DensityAt dY.measure D x)

/-- Extension through the cone at small dilation eigenvalues, with an
inhomogeneous version for densities and a homogeneous uniqueness assertion. -/
def ConeExtensionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
    [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    (dY : AdditiveHaarMeasure Y), HasCentralRadical F Y → center F Y = ⊥ →
    0 < Module.finrank F Y → ∀ t : Fˣ, Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0) →
    ∀ c : ℂ, ‖c‖ ≤ ‖Tempered.dilationRadius t‖ ^ Module.finrank F Y →
    ∀ D : Distribution Y, InnerActions F (ScalesOn D Set.univ) →
    let E := D.comp (scalarDilation (t ^ 2)).toLinearMap - c • D
    ((∀ x ∉ tripleCone Y, DensityAt dY.measure D x) →
      (∀ x, DensityAt dY.measure E x) → ∀ x, DensityAt dY.measure D x) ∧
    ((∀ f : SchwartzBruhat Y, (∀ x ∈ tripleCone Y, f x = 0) → D f = 0) → E = 0 → D = 0)

/-- Reduction by dimension and the square-dilation action. -/
def ConicGermReductionStatement : Prop :=
  ConicHoweStatement → ConicDescentStatement → ConeExtensionStatement → ConicGermDensityStatement

#check @ConicGerm.InnerActions
#check @ConicGerm.LevelCovariance
#check @ConicGerm.InnerLevels
#check @ConicGerm.DensityAt
#check @ConicGerm.Criterion
#check ConicHoweStatement
#check ConicDescentStatement
#check ConeExtensionStatement
#check ConicGermReductionStatement

end Langlands.Endoscopy.LieTrace
