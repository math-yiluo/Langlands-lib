import Langlands.Endoscopy.Tempered.IncidentDiscriminantStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.LocalField.ResidueNormalization

/-! # The absolute discriminant weight in self-dual measures -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

universe f y b u

/-- At a limiting orbit the two self-dual volumes are related by the
square root of the absolute discriminant of the original orbit. -/
def IncidentWeightStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y]
    [FiniteDimensional F Y] [MeasurableSpace Y] [BorelSpace Y]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    [MeasurableSpace B] [BorelSpace B] {I : Type u} [Fintype I] [DecidableEq I]
    (ψ : UnitaryAdditiveCharacter F) (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y)
    (C : Y → B →ₗ[F] Y) (b : Basis I F B) (k : I → ℕ) (X x : Y) (L : AddSubgroup Y),
    let c := fun w i => C w (b i)
    let γ := β.comp (C X) (C X)
    β.IsSymm → β.Nondegenerate → (∀ w y z, β y (d w z) = -β (d w y) z) →
    (∀ z, Continuous (fun w => d w z)) → (∀ i, Continuous (fun w => c w i)) →
    (∀ᶠ w in 𝓝 x, (C w).range = LinearMap.ker (d w)) → Function.Injective (C x) →
    finrank F (Y ⧸ LinearMap.ker (d X)) = ∑ i, 2 * k i →
    x ∈ closure (frameDilationLocus β d c k X) → detModuloKernel (d X) ≠ 0 →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    (∀ y, (∀ z ∈ L, ψ.complex (β z (d x y)) = 1) ↔ ∃ t, y - C x t ∈ L) →
    γ.Nondegenerate ∧
      (pairingSelfDualMeasure ψ γ).real ((C x) ⁻¹' (L : Set Y)) =
        Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (detModuloKernel (d X))) *
          (pairingSelfDualMeasure ψ β).real (L : Set Y)

end Langlands.Endoscopy.Tempered
