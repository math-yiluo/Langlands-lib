import Langlands.Global.Factors.CuspidalPartialPairOrderOneStatement

/-! # Partial cuspidal pair orders at one over totally complex fields -/

universe u uQ

set_option autoImplicit false

namespace Langlands.Global

open NumberField Automorphic CuspidalPairBoundaryNonvanishing
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

/-- The partial pair order-one assertion at a fixed number field. -/
def CuspidalPartialPairOrderOneAt
    (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] : Prop :=
  ∀ (r t : ℕ) (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t),
    HasUnitaryCentralCharacter T → HasUnitaryCentralCharacter T' →
  ∀ (P : CuspidalSpectralPresentation.{u, uQ} T)
    (P' : CuspidalSpectralPresentation.{u, uQ} T')
    (S : Finset (FinitePlace F)) (hP : P.exceptional ⊆ S) (hP' : P'.exceptional ⊆ S)
    (L : ℂ → ℂ), IsPartialPairLFunction P P' hP hP' L →
    let isDual := ∃ hrt : r = t,
      OperatorRealization.IsContragredientOf (n := t + 1) (hrt ▸ T.realization) T'.realization
    (isDual → meromorphicOrderAt L 1 = -1) ∧
      (¬ isDual → meromorphicOrderAt L 1 = 0)

/-- The exact orders at one for partial cuspidal pair products over totally complex fields. -/
def CuspidalPartialPairOrderOneTCStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] [IsTotallyComplex F]
    [CompactSpace (AdeleQuotient F)], CuspidalPartialPairOrderOneAt.{u, uQ} F

end Langlands.Global
