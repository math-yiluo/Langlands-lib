import Langlands.Correspondence.HenniartLadicInduction
import Langlands.Correspondence.HenniartLadicInductionModel
import Langlands.Correspondence.Laumon.InducedRestrictionMackey
import Langlands.Correspondence.Laumon.SlopesDirectSum
import Langlands.Correspondence.Laumon.SlopesProof

/-!
# Swan conductor of the restriction of a finite-index induction

The Mackey equivalence identifies the restricted induction with the finite
direct sum of the induced conjugates. Continuity and a finite model of the
restricted induction give finite slope support. By invariance of the slope
spaces under equivalence, the direct sum has finite slope support, so
additivity of the weighted slope dimensions gives the formula.
-/

noncomputable section

universe uK uΩ uG uD uH uV uT

namespace Langlands.Henniart.Laumon

open FiniteRepresentation
open LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

/-- Mackey's formula for `ladicSwan`, in the independent universes of
`InducedRestrictionSwanStatement`. -/
theorem inducedRestrictionSwan : InducedRestrictionSwanStatement.{uK, uΩ, uG, uD, uH, uV, uT} := by
  intro K _ _ _ _ Ω _ _ _ ℓ _ hℓ
    G _ _ _ D _ _ _ H _ _ f hf hP ιD hιD ιH hιH _ A hAc hAd T _ s hs
  let B := restrict ιD (induceAlong ιH hιH.injective A)
  let C (t : T) := induce (restrictInduceSubgroup ιD ιH (s t))
    (restrict (restrictInduceConj ιD ιH hιH.injective (s t)) A)
  let e : FiniteRepresentation.Equiv B (directSum C) :=
    restrictInduceEquiv ιD ιH hιH.injective A s hs
  have hc : IsLadicContinuous ℓ B :=
    LocalNumerical.isLadicContinuous_restrict ℓ ιD hιD
      (LocalNumerical.isLadicContinuous_induceAlong ℓ ιH hιH.injective
        (InductionAlong.isOpen_range ιH hιH)
        (InductionAlong.continuous_rangeInverse ιH hιH.isEmbedding) hAc)
  have hd : IsLadicDefinedOverFiniteExtension ℓ B :=
    LocalNumerical.isLadicDefinedOverFiniteExtension_restrict ℓ ιD
      (LocalNumerical.isLadicDefinedOverFiniteExtension_induceAlong ℓ ιH hιH.injective hAd)
  have hfin : (slopeSupport f B).Finite :=
    ((slopesExact.{uK, uΩ, uD, max uG uV} K Ω ℓ hℓ D f hf hP).1 B hc hd).1
  have hsum : (slopeSupport f (directSum C)).Finite := by
    refine hfin.subset ?_
    intro μ hμ
    change slopeSummand f (directSum C) μ ≠ ⊥ at hμ
    change slopeSummand f B μ ≠ ⊥
    intro hz
    apply hμ
    rw [← slopeSummand_map_equiv f e μ, hz, Submodule.map_bot]
  exact (ladicSwan_eq_of_equiv f e).trans (ladicSwan_directSum f C hsum)

end Langlands.Henniart.Laumon
