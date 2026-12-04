import Langlands.Global.Factors.CuspidalInducingExponentRecoveryStatement
import Langlands.Global.Factors.CuspidalNormPowerTwist
import Langlands.Global.Factors.CuspidalCommonSplitCentreTwist
import Langlands.Automorphic.CuspidalOperatorUnitaryMultiplicityOneReduction

/-! # Recovering the inducing exponent from the positive split centre -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Global

open NumberField
open scoped NNReal NumberField
open Automorphic (CuspidalOperatorRealization OperatorRealization PositiveRankCuspidalClass
  centralIdeleCharacter)
open CuspidalPairPoles

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r : ℕ}

private theorem centralIdeleCharacter_full_eq_one (T : CuspidalOperatorRealization F r)
    (hT : IsTrivialOnSplitCentre T) (χ : HeckeCharacter F) (hχ : T.HasCentralCharacter χ)
    (a : ℝ≥0ˣ) :
    centralIdeleCharacter F χ (PositiveRealIdeles.full F a) = 1 := by
  obtain ⟨f, x, hx⟩ := T.realization.exists_evaluate_ne_zero T.irreducible
  have he := T.realization.centralCharacter_evaluate χ hχ f (PositiveRealIdeles.full F a) x
  rw [hT _ (isPositiveArchimedeanScalar_positiveRealIdeles a) f x] at he
  apply Units.ext
  exact mul_right_cancel₀ hx (he.symm.trans (one_mul _).symm)

private theorem normPowerTwist_hasCentralCharacter (T : CuspidalOperatorRealization F r)
    (χ : HeckeCharacter F) (hχ : T.HasCentralCharacter χ) (z : ℂ) :
    (T.heckeDeterminantTwist (HeckeCharacter.normPower F z)).HasCentralCharacter
      (HeckeCharacter.normPower F z ^ (r + 1) * χ) := by
  change (T.realization.heckeDeterminantTwist _).toFiniteRealization.HasCentralCharacter _
  rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
  exact T.realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter _ χ hχ

private theorem normPowerCentralCharacter_exp (T : CuspidalOperatorRealization F r)
    (hT : IsTrivialOnSplitCentre T) (χ : HeckeCharacter F) (hχ : T.HasCentralCharacter χ)
    (z : ℂ) (t : ℝ) :
    ((centralIdeleCharacter F (HeckeCharacter.normPower F z ^ (r + 1) * χ)
      (PositiveRealIdeles.full F (PositiveRealTorus.expUnit t)) : ℂˣ) : ℂ) =
      Complex.exp (z * ((Module.finrank ℚ F * (r + 1) : ℕ) : ℂ) * (t : ℂ)) := by
  let a := PositiveRealIdeles.full F (PositiveRealTorus.expUnit t)
  change (((HeckeCharacter.normPower F z ^ (r + 1) * χ) (ideleClassMap F a) : ℂˣ) : ℂ) = _
  rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul,
    Units.val_pow_eq_pow_val]
  change ((centralIdeleCharacter F (HeckeCharacter.normPower F z) a : ℂˣ) : ℂ) ^ (r + 1) *
    ((centralIdeleCharacter F χ a : ℂˣ) : ℂ) = _
  rw [centralIdeleCharacter_full_eq_one T hT χ hχ (PositiveRealTorus.expUnit t),
    Units.val_one, mul_one]
  dsimp only [a]
  rw [NormPowerTwist.normPower_full_expUnit, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem hasDerivAt_exp_mul_real_zero (w : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ))) w 0 := by
  simpa only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, one_mul,
    mul_one] using
    (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul w).cexp

/-- Equality of the full cuspidal classes recovers the split-centre exponent by
restriction to the positive real scalar ideles. The common twist then cancels. -/
theorem cuspidalInducingExponentRecovery : CuspidalInducingExponentRecoveryStatement.{u} := by
  intro F _ _ _ r s T T' z z' hT hT' heq
  have hrs : r = s :=
    Nat.succ.inj (congrArg (PositiveRankCuspidalClass.rank : PositiveRankCuspidalClass F → ℕ) heq)
  subst s
  have hClass := PositiveRankCuspidalClass.ofFixedRank_injective (F := F) r heq
  obtain ⟨e⟩ := ((T.heckeDeterminantTwist (HeckeCharacter.normPower F z)).isoClass_eq_iff _).1 hClass
  obtain ⟨χ, hχ, _⟩ := T.realization.existsUnique_hasCentralCharacter T.irreducible
  obtain ⟨χ', hχ', _⟩ := T'.realization.existsUnique_hasCentralCharacter T'.irreducible
  let V' := T'.heckeDeterminantTwist (HeckeCharacter.normPower F z')
  have hCentral : HeckeCharacter.normPower F z ^ (r + 1) * χ =
      HeckeCharacter.normPower F z' ^ (r + 1) * χ' :=
    (V'.realization.existsUnique_hasCentralCharacter V'.irreducible).unique
      (OperatorRealization.Equivalence.hasCentralCharacter e
        (normPowerTwist_hasCentralCharacter T χ hχ z))
      (normPowerTwist_hasCentralCharacter T' χ' hχ' z')
  let N := Module.finrank ℚ F * (r + 1)
  have hNnat : N ≠ 0 :=
    Nat.mul_ne_zero Module.finrank_pos.ne' (Nat.succ_ne_zero r)
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hNnat
  have hExp : (fun t : ℝ => Complex.exp (z * (N : ℂ) * (t : ℂ))) =
      fun t : ℝ => Complex.exp (z' * (N : ℂ) * (t : ℂ)) := by
    funext t
    have ht := congrArg (fun θ : HeckeCharacter F =>
      ((centralIdeleCharacter F θ (PositiveRealIdeles.full F (PositiveRealTorus.expUnit t)) :
        ℂˣ) : ℂ)) hCentral
    simpa only [normPowerCentralCharacter_exp T hT χ hχ, normPowerCentralCharacter_exp T' hT' χ' hχ']
      using ht
  have hDeriv := hasDerivAt_exp_mul_real_zero (z' * (N : ℂ))
  rw [← hExp] at hDeriv
  have hz : z = z' :=
    mul_right_cancel₀ hN ((hasDerivAt_exp_mul_real_zero (z * (N : ℂ))).unique hDeriv)
  subst z'
  exact ⟨rfl, congrArg (PositiveRankCuspidalClass.ofFixedRank (F := F))
    (CuspidalCommonSplitCentreTwist.isoClass_eq_of_twist_eq (HeckeCharacter.normPower F z) hClass)⟩

end Langlands.Global
