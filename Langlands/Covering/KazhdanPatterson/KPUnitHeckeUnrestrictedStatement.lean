import Langlands.Covering.KazhdanPatterson.KPUnitHeckeFactorial

/-! # Tame unit orbital transfer in arbitrary rank -/

namespace Langlands.KazhdanPatterson

open KTheory ValuativeRel CharZeroLocalField LocalField

/-- The unit orbital identity for every tame degree, including degrees sharing
factors with composite integers up to the rank. -/
def KPUnitHeckeUnrestrictedStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n],
  residueNormalizedAbsoluteValue F (n : F) = 1 →
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) →
    ∀ ε : rootsOfUnity n F →* ℂˣ, Function.Injective ε → KPUnitHeckeComparison r hn H ε

end Langlands.KazhdanPatterson
