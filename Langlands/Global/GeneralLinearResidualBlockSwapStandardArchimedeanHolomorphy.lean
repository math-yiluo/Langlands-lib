import Langlands.Global.GeneralLinearResidualBlockSwapStandardArchimedeanData
import Langlands.Global.Factors.CuspidalArchimedeanBlockSwapHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedValueUniqueness
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReductionProof
import Langlands.Global.Factors.CuspidalPairEisensteinJointFactorization

/-! # Normalized block swaps at the standard archimedean pair blocks

For the standard pair blocks `standardPairBlocks bR bR' bC bC' hbC hbC'` of place parameters of
two cuspidal realizations, this module proves that the archimedean normalizing factors of the
interchange of the two blocks do not depend on the choice of Langlands parameters of the blocks,
and, assuming the archimedean form of Mœglin–Waldspurger's Proposition I.10, that the normalized
operator is holomorphic at `placeParameter r t z` for `Re z` larger than a negative margin. See
the paired Markdown. -/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean ArchimedeanSection
open LocalFactor.Archimedean
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

/-- The archimedean normalized operators of the interchange of the two blocks are holomorphic
at `z`: at every infinite place `i` the normalized operator `N(w, π i, ·)` of the two-block
representation `π i`, for the standard parameter system `standardPlaceSystem i` and the additive
character of the unit `a i`, is holomorphic at `placeParameter r t z`. -/
def IsArchimedeanBlockSwapNormalizedHolomorphicAt
    (π : ∀ i : Index F, Blocks (placeField i) (blockShape r t))
    (a : ∀ i : Index F, (placeField i)ˣ) (z : ℂ) : Prop :=
  ∀ i, IsNormalizedHolomorphicAt (standardPlaceSystem i) (a i) (B := blockShape r t)
    LocalJacquet.swapBlocks (π i) (placeParameter r t z)

variable [CompactSpace (AdeleQuotient F)]

/-- **Uniqueness of the archimedean normalizing factors.** Let `bR v`, `bC v` be place
parameters of a cuspidal realization `T₀` of rank `r + 1` and `bR' v`, `bC' v` place parameters
of a cuspidal realization `T₁` of rank `t + 1`. At every infinite place `i` and for every unit
`a`, any two choices `ds`, `ds'` of Langlands parameters of the standard pair blocks give the
same normalizing numerator and the same normalizing denominator of the interchange of the two
blocks. -/
theorem standardPairBlocks_normalizingFactors_eq (T₀ : CuspidalOperatorRealization F r)
    (T₁ : CuspidalOperatorRealization F t) {bR bR' : RP → List RealBlock}
    {bC bC' : CP → List ComplexCharacterData} {hbC : ∀ v, (bC v).length = r + 1}
    {hbC' : ∀ v, (bC' v).length = t + 1}
    (hR : ∀ v, T₀.realization.HasRealPlaceParameter v (bR v) ∧
      T₁.realization.HasRealPlaceParameter v (bR' v))
    (hC : ∀ v, T₀.realization.HasComplexPlaceParameter v (bC v) ∧
      T₁.realization.HasComplexPlaceParameter v (bC' v))
    (i : Index F) (a : (placeField i)ˣ)
    (ds ds' : Fin (blockShape r t).length → List (standardPlaceSystem i).Param)
    (hds : IsBlockParameters (standardPlaceSystem i)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i) ds)
    (hds' : IsBlockParameters (standardPlaceSystem i)
      (standardPairBlocks bR bR' bC bC' hbC hbC' i) ds') :
    normalizingNumerator (standardPlaceSystem i) LocalJacquet.swapBlocks ds =
        normalizingNumerator (standardPlaceSystem i) LocalJacquet.swapBlocks ds' ∧
      normalizingDenominator (standardPlaceSystem i) LocalJacquet.swapBlocks ds a =
        normalizingDenominator (standardPlaceSystem i) LocalJacquet.swapBlocks ds' a := by
  rcases i with v | v
  · have hI₀ : (realStandardBlock (r + 1) (bR v)).IsIrreducibleAdmissible :=
      T₀.isIrreducibleAdmissible_realStandardBlock v (hR v).1
    have hI₁ : (realStandardBlock (t + 1) (bR' v)).IsIrreducibleAdmissible :=
      T₁.isIrreducibleAdmissible_realStandardBlock v (hR v).2
    have hg₀ : IsRealGenericGKModule (r + 1) (realStandardBlock (r + 1) (bR v)).gkLie :=
      isRealGeneric_of_hasRealPlaceParameter T₀ (hR v).1
    have hg₁ : IsRealGenericGKModule (t + 1) (realStandardBlock (t + 1) (bR' v)).gkLie :=
      isRealGeneric_of_hasRealPlaceParameter T₁ (hR v).2
    have hp₀ : IsRealLanglandsParameter (realStandardBlock (r + 1) (bR v)) (ds (0 : Fin 2)) :=
      hds (0 : Fin 2)
    have hp₀' : IsRealLanglandsParameter (realStandardBlock (r + 1) (bR v)) (ds' (0 : Fin 2)) :=
      hds' (0 : Fin 2)
    have hp₁ : IsRealLanglandsParameter (realStandardBlock (t + 1) (bR' v)) (ds (1 : Fin 2)) :=
      hds (1 : Fin 2)
    have hp₁' : IsRealLanglandsParameter (realStandardBlock (t + 1) (bR' v)) (ds' (1 : Fin 2)) :=
      hds' (1 : Fin 2)
    have hperm : ∀ k : Fin 2, (ds k).Perm (ds' k) := Fin.forall_fin_two.mpr
      ⟨realLanglandsParameter_perm_of_generic hI₀ hg₀ hp₀ hp₀',
        realLanglandsParameter_perm_of_generic hI₁ hg₁ hp₁ hp₁'⟩
    exact normalizingFactors_eq_of_perm realParameterSystem LocalJacquet.swapBlocks a
      realPairFactors_perm.1 (realPairFactors_perm.2 a) hperm
  · exact complex_normalizingFactors_eq
      (Langlands.Global.GeneralLinearResidual.complexStandardPairBlocks_isIrreducibleAdmissible
        T₀ T₁ v (hC v).1 (hC v).2) LocalJacquet.swapBlocks a ds ds' hds hds'

/-- The real part of the difference of the two archimedean parameters is `Re s`. -/
theorem placeParameter_sub_re (s : ℂ) :
    (placeParameter r t s (0 : Fin 2) - placeParameter r t s (1 : Fin 2)).re = s.re :=
  congrArg Complex.re (placeParameter_sub s)

/-- **Holomorphy at the standard archimedean pair blocks.** Assume the archimedean form of
Mœglin–Waldspurger's Proposition I.10 (`UnitaryHolomorphyStatement`), and let `bR v`, `bC v` be
place parameters of a cuspidal realization `T₀` and `bR' v`, `bC' v` place parameters of a
cuspidal realization `T₁`, both with unitary central characters. Then at every infinite place
`i` there is `ε > 0` such that for every unit `a` and every `z` with `-ε < Re z` the normalized
operator of the interchange of the two standard pair blocks, for the standard parameter system
and the character of `a`, is holomorphic at `placeParameter r t z`. -/
theorem standardPairBlocks_normalizedHolomorphicAt (hMW : UnitaryHolomorphyStatement)
    (T₀ : CuspidalOperatorRealization F r) (T₁ : CuspidalOperatorRealization F t)
    (hT₀ : HasUnitaryCentralCharacter T₀) (hT₁ : HasUnitaryCentralCharacter T₁)
    {bR bR' : RP → List RealBlock}
    {bC bC' : CP → List ComplexCharacterData} {hbC : ∀ v, (bC v).length = r + 1}
    {hbC' : ∀ v, (bC' v).length = t + 1}
    (hR : ∀ v, T₀.realization.HasRealPlaceParameter v (bR v) ∧
      T₁.realization.HasRealPlaceParameter v (bR' v))
    (hC : ∀ v, T₀.realization.HasComplexPlaceParameter v (bC v) ∧
      T₁.realization.HasComplexPlaceParameter v (bC' v))
    (i : Index F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : (placeField i)ˣ) (z : ℂ), -ε < z.re →
      IsNormalizedHolomorphicAt (standardPlaceSystem i) a (B := blockShape r t)
        LocalJacquet.swapBlocks (standardPairBlocks bR bR' bC bC' hbC hbC' i)
        (placeParameter r t z) := by
  have h := cuspidalArchimedeanBlockSwapHolomorphy.{u} hMW F r t T₀ T₁ hT₀ hT₁
  rcases i with v | v
  · obtain ⟨ε, hε, hH⟩ := h.1 v (bR v) (bR' v) (hR v).1 (hR v).2
    exact ⟨ε, hε, fun a z hz => (hH a (placeParameter r t z)
      ((placeParameter_sub_re (r := r) (t := t) z).symm ▸ hz)).1⟩
  · obtain ⟨ε, hε, hH⟩ := h.2 v (bC v) (bC' v) (hC v).1 (hC v).2
    exact ⟨ε, hε, fun a z hz => (hH a (placeParameter r t z)
      ((placeParameter_sub_re (r := r) (t := t) z).symm ▸ hz)).1⟩

/-- Under the hypotheses of `standardPairBlocks_normalizedHolomorphicAt`, the archimedean
normalized operators are holomorphic at `placeParameter r t z` for every `z` with `0 ≤ Re z`
and all units `a i`. -/
theorem standardPairBlocks_normalizedHolomorphicAt_of_nonneg (hMW : UnitaryHolomorphyStatement)
    (T₀ : CuspidalOperatorRealization F r) (T₁ : CuspidalOperatorRealization F t)
    (hT₀ : HasUnitaryCentralCharacter T₀) (hT₁ : HasUnitaryCentralCharacter T₁)
    {bR bR' : RP → List RealBlock}
    {bC bC' : CP → List ComplexCharacterData} {hbC : ∀ v, (bC v).length = r + 1}
    {hbC' : ∀ v, (bC' v).length = t + 1}
    (hR : ∀ v, T₀.realization.HasRealPlaceParameter v (bR v) ∧
      T₁.realization.HasRealPlaceParameter v (bR' v))
    (hC : ∀ v, T₀.realization.HasComplexPlaceParameter v (bC v) ∧
      T₁.realization.HasComplexPlaceParameter v (bC' v))
    (a : ∀ i : Index F, (placeField i)ˣ) {z : ℂ} (hz : 0 ≤ z.re) :
    IsArchimedeanBlockSwapNormalizedHolomorphicAt
      (standardPairBlocks bR bR' bC bC' hbC hbC') a z := fun i => by
  obtain ⟨ε, hε, hH⟩ := standardPairBlocks_normalizedHolomorphicAt hMW T₀ T₁ hT₀ hT₁ hR hC i
  exact hH (a i) z (by linarith)

end Langlands.Global.CuspidalPairEisenstein
