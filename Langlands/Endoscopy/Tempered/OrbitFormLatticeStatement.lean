import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier

/-! # A compact open subgroup self-dual modulo the radical of an orbit form -/

namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe f y

/-- For an alternating form represented by an endomorphism using a symmetric
perfect pairing, there is a compact open subgroup whose annihilator is its
sum with the kernel of the endomorphism. -/
def OrbitFormLatticeStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y]
    {β : LinearMap.BilinForm F Y}, β.IsSymm → β.Nondegenerate →
    ∀ d : Y →ₗ[F] Y, (∀ y, β y (d y) = 0) →
      ∃ M : AddSubgroup Y, IsOpen (M : Set Y) ∧ IsCompact (M : Set Y) ∧
        ∀ y, (∀ z ∈ M, ψ.complex (β z (d y)) = 1) ↔
          y ∈ M ⊔ (LinearMap.ker d).toAddSubgroup

end Langlands.Endoscopy.Tempered
