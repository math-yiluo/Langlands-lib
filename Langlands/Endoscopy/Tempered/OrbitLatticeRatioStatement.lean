import Langlands.Endoscopy.Tempered.QuotientLatticeVolumeStatement

/-! # The volume ratio for a lattice self-dual modulo an orbit stabilizer -/

namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis

universe f y b

/-- The ambient to centralizer volume ratio is independent of the lattice
when its image modulo the kernel is self-dual for the orbit pairing. -/
def OrbitLatticeRatioStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {B : Type b} [AddCommGroup B] [Module F B] [FiniteDimensional F B] [TopologicalSpace B]
    [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]
    (ψ : UnitaryAdditiveCharacter F) (μ : Measure Y) [μ.IsAddHaarMeasure]
    (ν : Measure B) [ν.IsAddHaarMeasure] (β : LinearMap.BilinForm F Y)
    (d : Y →ₗ[F] Y) (C : B →ₗ[F] Y) (L M : AddSubgroup Y),
    β.IsSymm → β.Nondegenerate → (∀ y z, β z (d y) = -β (d z) y) →
    Function.Injective C → C.range = LinearMap.ker d →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    (∀ y, (∀ z ∈ L, ψ.complex (β z (d y)) = 1) ↔
      y ∈ L ⊔ (LinearMap.ker d).toAddSubgroup) →
    IsOpen (M : Set Y) → IsCompact (M : Set Y) →
    (∀ y, (∀ z ∈ M, ψ.complex (β z (d y)) = 1) ↔
      y ∈ M ⊔ (LinearMap.ker d).toAddSubgroup) →
    (μ.real (L : Set Y) : ℂ) / (ν.real (C ⁻¹' (L : Set Y)) : ℂ) =
      (μ.real (M : Set Y) : ℂ) / (ν.real (C ⁻¹' (M : Set Y)) : ℂ)

end Langlands.Endoscopy.Tempered
