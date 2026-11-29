import Langlands.Correspondence.Laumon.FourierRealization

/-!
# The arithmetic Fourier transform over the compactified target: proof

This module proves `ArithmeticFourierCompactifiedTargetStatement`. The square
```
D × A' --fourierCompletionChart--> D × D'
  |                                  |
  p                                  q̄
  v                                  v
  A'   ------fourierDualChart----->  D'
```
whose left side `p` is the proper part of `fourierProjectionCompactification k`, is cartesian
(`isPullback_fourierCompletionChart`). Since `q̄` is proper, the exchange morphism
`Rp_* ⋙ j_! ⟶ i'_! ⋙ Rq̄_*` of this square on bounded constructible `ℚ̄_ℓ`-complexes, for
`j = fourierDualChart k` and `i' = fourierCompletionChart k`, is an isomorphism
(`isIso_boundedConstructibleLowerStarOpenImmersionLowerShriekExchange_padicAlgCl`). Applied to
the complex `B_K` of `fourierKernelZeroExtension`, it identifies `Rq̄_* B̄_K[1]` with the
extension by zero along `A' ↪ D'` of the arithmetic transform of `K`
(`extendedFourierKernelLowerStarIso`). Restricting along `j`, the unit of `j_! ⊣ j^*` is an
isomorphism and gives the arithmetic transform back (`extendedFourierKernelRestrictionIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Square

variable (k : Type u) [Field k]

/-- The square of `Over (Spec k)` formed by the proper part `D × A' → A'` of
`fourierProjectionCompactification k`, the chart `fourierCompletionChart k : D × A' ↪ D × D'`,
the chart `fourierDualChart k : A' ↪ D'` and the projection `q̄ : D × D' → D'` is cartesian:
it is the square of projective lines over the base change `A' → D'`
(`Scheme.isPullback_overProjectiveLineMap`), which is cartesian in schemes, hence in
`Over (Spec k)`. -/
theorem isPullback_fourierCompletionChart :
    IsPullback (fourierProjectionCompactification k).overG (fourierCompletionChart k)
      (fourierDualChart k) (Scheme.overProjectiveLineProj (fourierDualCompletion k)) :=
  IsPullback.of_map (Over.forget _)
    (Over.OverMorphism.ext (Scheme.isPullback_overProjectiveLineMap (fourierDualChart k)).flip.w)
    (Scheme.isPullback_overProjectiveLineMap (fourierDualChart k)).flip

end Square

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- `Rq̄_* B̄_K[1] ≅ j_! FTψ(K)`, functorially in `K`, for `q̄ : D × D' → D'` the projection and
`j : A' ↪ D'` the chart: the inverse of the exchange isomorphism
`Rp_* ⋙ j_! ≅ i'_! ⋙ Rq̄_*` of the cartesian square `isPullback_fourierCompletionChart` applied
to `B_K`, followed by the commutation of `j_!` with the shift. -/
def extendedFourierKernelLowerStarIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    extendedFourierKernel k ℓ ψ ⋙
        boundedConstructibleLowerStarOfIsProper ℓ
          (Scheme.overProjectiveLineProj (fourierDualCompletion k)) ⋙
        shiftFunctor _ (1 : ℤ) ≅
      boundedConstructibleArithmeticFourier k ℓ ψ ⋙
        boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierDualChart k) :=
  have := isIso_boundedConstructibleLowerStarOpenImmersionLowerShriekExchange_padicAlgCl ℓ
    (isPullback_fourierCompletionChart k)
  Functor.isoWhiskerLeft (fourierKernelZeroExtension k ℓ ψ)
    (Functor.isoWhiskerRight
        (asIso (boundedConstructibleLowerStarOpenImmersionLowerShriekExchange ℓ
          (isPullback_fourierCompletionChart k))).symm (shiftFunctor _ (1 : ℤ)) ≪≫
      Functor.isoWhiskerLeft
        (boundedConstructibleLowerStar ℓ
          ((fourierProjectionCompactification k).overG (f := fourierSecondProjection k)))
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierDualChart k)).commShiftIso (1 : ℤ)).symm)

/-- `j^* Rq̄_* B̄_K[1] ≅ FTψ(K)`, functorially in `K`: `extendedFourierKernelLowerStarIso`
followed by the inverse of the unit of the adjunction `j_! ⊣ j^*` along the open immersion
`j = fourierDualChart k`, which is an isomorphism. -/
def extendedFourierKernelRestrictionIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    extendedFourierKernel k ℓ ψ ⋙
        boundedConstructibleLowerStarOfIsProper ℓ
          (Scheme.overProjectiveLineProj (fourierDualCompletion k)) ⋙
        shiftFunctor _ (1 : ℤ) ⋙
        boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierDualChart k) ≅
      boundedConstructibleArithmeticFourier k ℓ ψ :=
  Functor.isoWhiskerRight (extendedFourierKernelLowerStarIso k ℓ ψ)
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierDualChart k)) ≪≫
    Functor.isoWhiskerLeft (boundedConstructibleArithmeticFourier k ℓ ψ)
      (asIso (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
        (Profinite.padicAlgClRingObj ℓ) ℓ (fourierDualChart k)).unit).symm ≪≫
    Functor.rightUnitor _

/-- **The transform over the compactified target.**
`ArithmeticFourierCompactifiedTargetStatement` holds. -/
theorem arithmeticFourierCompactifiedTarget :
    ArithmeticFourierCompactifiedTargetStatement.{u} :=
  fun k _ _ ℓ _ _ ψ =>
    ⟨⟨extendedFourierKernelRestrictionIso k ℓ ψ⟩, ⟨extendedFourierKernelLowerStarIso k ℓ ψ⟩⟩

end Langlands.Henniart.Laumon
