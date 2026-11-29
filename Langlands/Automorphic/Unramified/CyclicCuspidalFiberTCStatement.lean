import Langlands.Automorphic.Unramified.CyclicCuspidalFiberStatement

/-! # The cyclic cuspidal fibre over a totally complex lower field -/

universe uF uE uS uT

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Unramified

/-- The cyclic cuspidal fibre assertion for a fixed cyclic extension. -/
def CyclicCuspidalFiberAt (F : Type uF) (E : Type uE) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [CompactSpace (AdeleQuotient F)] : Prop :=
  ∀ (r : ℕ) (c d : CuspidalOperatorRealization.IsoClass F r)
    (s t : SpectralSystem (FinitePlace F) (r + 1)),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{uF, uS} c s →
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{uF, uT} d t →
    SpectralSystem.SameResidueDegreePowers E s t →
    ∃ χ : HeckeCharacter F, χ.IsTrivialOnNorm E ∧
      CuspidalOperatorRealization.IsoClass.IsFiniteOrderDeterminantTwist χ c d

/-- The cyclic cuspidal fibre assertion over a totally complex lower field. -/
def CyclicCuspidalFiberTCStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [CompactSpace (AdeleQuotient F)],
    CyclicCuspidalFiberAt.{uF, uE, uS, uT} F E

end Langlands.Automorphic.Unramified
