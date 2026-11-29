import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingStatement

/-! # Boundary nonvanishing of cuspidal pair products over totally complex fields -/

noncomputable section

universe u uQ

set_option autoImplicit false

namespace Langlands.Global

open NumberField Automorphic CuspidalPairBoundaryNonvanishing
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

/-- Existence and boundary nonvanishing of the actual partial cuspidal pair products
at a fixed field. -/
def CuspidalPairBoundaryNonvanishingAt
    (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] : Prop :=
  ∀ (r t : ℕ) (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t),
    HasUnitaryCentralCharacter T → HasUnitaryCentralCharacter T' →
  ∀ (P : CuspidalSpectralPresentation.{u, uQ} T)
    (P' : CuspidalSpectralPresentation.{u, uQ} T')
    (S : Finset (FinitePlace F)) (hP : P.exceptional ⊆ S) (hP' : P'.exceptional ⊆ S),
    (∃ L : ℂ → ℂ, IsPartialPairLFunction P P' hP hP' L) ∧
      ∀ L : ℂ → ℂ, IsPartialPairLFunction P P' hP hP' L →
        ∀ y : ℝ, meromorphicOrderAt L (1 + y * Complex.I) ≤ 0

/-- Partial cuspidal pair products over totally complex fields have meromorphic
representatives and no zeros on `Re s = 1`. -/
def CuspidalPairBoundaryNonvanishingTCStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] [IsTotallyComplex F]
    [CompactSpace (AdeleQuotient F)], CuspidalPairBoundaryNonvanishingAt.{u, uQ} F

end Langlands.Global
