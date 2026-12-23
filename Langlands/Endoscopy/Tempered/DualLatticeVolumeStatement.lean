import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.LocalField.ResidueNormalization

/-! # A dual lattice volume formula for a change of pairing -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

universe f y u

/-- The Fourier inversion constant for a symmetric form is determined by
the product of volumes for a second pairing and the Gram determinant ratio.
The second pairing may be nonsymmetric. -/
def DualLatticeVolumeStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    (ψ : UnitaryAdditiveCharacter F) (μ : Measure Y) [μ.IsAddHaarMeasure]
    (β α : BilinForm F Y) {I : Type u} [Fintype I] [DecidableEq I]
    (b : Basis I F Y) (D : F) (L : AddSubgroup Y),
    β.IsSymm → β.Nondegenerate → D ≠ 0 →
    (α.toMatrix b).det = D * (β.toMatrix b).det →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    bicharacterFourierConstant μ (pairingCharacter ψ β) =
      LocalField.residueNormalizedAbsoluteValue F D * μ.real (L : Set Y) *
        μ.real {y | ∀ z ∈ L, ψ.complex (α z y) = 1}

end Langlands.Endoscopy.Tempered
