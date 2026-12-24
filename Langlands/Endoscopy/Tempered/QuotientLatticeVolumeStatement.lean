import Langlands.Endoscopy.Tempered.DualLatticeVolumeStatement

/-! # Haar normalization from a self-dual quotient lattice -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

universe f y b u

/-- The ratio of ambient to centralizer volumes on a lattice that is self-dual
modulo the centralizer, with the relative Gram determinant as correction. -/
def QuotientLatticeVolumeStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {B : Type b} [AddCommGroup B] [Module F B] [FiniteDimensional F B] [TopologicalSpace B]
    [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]
    (ψ : UnitaryAdditiveCharacter F) (μ : Measure Y) [μ.IsAddHaarMeasure]
    (ν : Measure B) [ν.IsAddHaarMeasure] (β : BilinForm F Y) (γ : BilinForm F B)
    (ω : BilinForm F Y) (C : B →ₗ[F] Y) (R : Y →ₗ[F] B) {I : Type u} [Fintype I] [DecidableEq I]
    (M : Basis I F Y) (D : F) (L : AddSubgroup Y),
    β.IsSymm → β.Nondegenerate → γ.IsSymm → γ.Nondegenerate →
    Function.LeftInverse R C → (∀ b y, ω (C b) y = 0) → D ≠ 0 →
    ((γ.comp R R + ω).toMatrix M).det = D * (β.toMatrix M).det →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    (∀ y, (∀ z ∈ L, ψ.complex (ω z y) = 1) ↔ ∃ b, y - C b ∈ L) →
    bicharacterFourierConstant μ (pairingCharacter ψ β) * ν.real (C ⁻¹' (L : Set Y)) ^ 2 =
      LocalField.residueNormalizedAbsoluteValue F D * μ.real (L : Set Y) ^ 2 *
        bicharacterFourierConstant ν (pairingCharacter ψ γ)

end Langlands.Endoscopy.Tempered
