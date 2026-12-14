import Langlands.Global.GeneralLinearResidualBlockSwapLocalRestriction

/-! # The centred local section of a twisted cuspidal pair -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open Automorphic AdelicBlockParabolic AdelicBlockDeterminantCharacter
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace
open Langlands.GeneralLinear Langlands.RankinSelberg Langlands.Unramified
open Langlands.GodementJacquet.TwoBlock PrimitiveAdelicHeight CompletionPadic

universe u w w'
variable {F : Type u} [Field F] [NumberField F] (v : FinitePlace F)
set_option quotPrecheck false
local notation "D" => (padicField v).canonicalTopologicalData

/-- The order of the residue field in the local normalization of the two-block line. -/
def blockSwapLocalCardinality : ℝ := (D).residueCardinality

variable (r t : ℕ) (s : ℂ)
local notation "B" => succBlockShape (twoBlockDegrees r t) (twoBlockDegrees_sum r t)
local notation:max "χ" i:max => (D).determinantUnramifiedCharacter
  (twoBlockDegrees r t i + 1) (twoBlockLinePhase r t (blockSwapLocalCardinality v) s i)

private theorem lineCharacter_eq_exp (i : Fin 2)
    (a : FiniteLocalGL F (twoBlockDegrees r t i + 1) v) :
    (χ i a : ℂ) = Complex.exp (s * twoBlockDirection r t i *
      (Real.log (((D).determinantNorm _ a : NNReal) : ℝ) : ℂ)) := by
  let x := GeneralLinear.determinant a
  have he : (((D).determinantNorm _ a : NNReal) : ℝ) = (D).normalizedAbs x := rfl
  rw [he, (D).normalizedAbs_of_ne_zero x.ne_zero, Real.log_zpow,
    (D).determinantUnramifiedCharacter_apply, Units.val_zpow_eq_zpow_val]
  simp only [twoBlockLinePhase, Units.val_mk0, ← Complex.exp_int_mul, blockSwapLocalCardinality]
  congr 1
  push_cast
  dsimp only [x]
  ring

private theorem halfModulus_twoBlockLine (L : (B).Levi (FiniteCompletion F v)) :
    ((D).leviHalfModulus B L : ℂ) =
      (Real.sqrt (Shahidi.twoBlockModulus (padicField v) (L 0) (L 1)) : ℂ) := by
  rw [(D).leviHalfModulus_apply, Real.coe_sqrt, (D).leviModulus_apply]
  change (Real.sqrt (((∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j => i < j),
    (D).determinantNorm _ (L i) ^ (twoBlockDegrees r t j + 1) /
      (D).determinantNorm _ (L j) ^ (twoBlockDegrees r t i + 1) : NNRealˣ) : NNReal) : ℝ) : ℂ) = _
  simp only [Fin.prod_univ_two, Finset.prod_filter]
  simp only [show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 0 by decide, lt_self_iff_false,
    ite_true, ite_false, one_mul, mul_one, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    NNReal.coe_div, NNReal.coe_pow]
  rfl

theorem levFactor_twoBlockLine (L : (B).Levi (FiniteCompletion F v)) :
    levFactor s (localLevi F r t v (L 0) (L 1)) =
      ((D).leviHalfModulus B L : ℂ) * ((χ 0 (L 0) : ℂ) * (χ 1 (L 1) : ℂ)) := by
  rw [halfModulus_twoBlockLine, lineCharacter_eq_exp, lineCharacter_eq_exp, ← Complex.exp_add]
  simp only [levFactor, coe_leviHalfCharacter, Real.coe_sqrt, leviCharacter_localLevi]
  congr 2
  let a := (((D).determinantNorm (r + 1) (L 0) : NNReal) : ℝ)
  let d := (((D).determinantNorm (t + 1) (L 1) : NNReal) : ℝ)
  have ha : 0 < a := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hd : 0 < d := NNReal.coe_pos.mpr (Units.zero_lt _)
  change s / ((r + t + 2 : ℕ) : ℂ) * (Real.log (a ^ (t + 1) / d ^ (r + 1)) : ℂ) =
    s * twoBlockDirection r t 0 * (Real.log a : ℂ) + s * twoBlockDirection r t 1 * (Real.log d : ℂ)
  rw [Real.log_div (pow_ne_zero _ ha.ne') (pow_ne_zero _ hd.ne'),
    Real.log_pow, Real.log_pow]
  simp [twoBlockDirection]
  ring

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ} {T : CuspidalOperatorRealization F r}
  {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F (r + t + 2) → ℂ}
  {S : Finset (FinitePlace F)}

local notation "N" => (r + t + 2)

/-- At every good place the local orbit of the twisted section satisfies the
normalized induction conditions for the centred two-block line. -/
theorem isTwoBlockLineSection_twisted (hφ : IsSection T T' φ)
    (hS : IsSphericalSectionOutside T T' S φ) (hv : v ∉ S)
    (P : CuspidalSpectralPresentation.{u,w} T) (Q : CuspidalSpectralPresentation.{u,w'} (dualRealization T'))
    (hI : (P.localComponent v).IsIrreducible) (hA : (P.localComponent v).IsAdmissible)
    (hP : v ∉ P.exceptional)
    (hI' : (Q.localComponent v).IsIrreducible) (hA' : (Q.localComponent v).IsAdmissible)
    (hQ : v ∉ Q.exceptional) (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ)
    (ha : Eigenvalues.ofTuple (twoBlockBaseTuple r t a 0) = P.spectralSystem.eigenvalues v hP)
    (hd : Eigenvalues.ofTuple (twoBlockBaseTuple r t a 1) = Q.spectralSystem.eigenvalues v hQ)
    (g : AdelicGL F N) (hg : comp F N v g = 1) :
    IsTwoBlockLineSection r t a (blockSwapLocalCardinality v) s (padicField v)
      (fun h => twisted φ s (g * adelicAt F N v h)) := by
  obtain ⟨M, p, hp, he⟩ := exists_blockSwapLocalCoefficient v hφ hS s g hg
  refine ⟨?_, blockSwapLocalCoefficient v s M p, ?_, ?_⟩
  · intro h k
    have hk : k.val ∈ (FiniteAdelicGL.localIntegral F N v).toSubgroup := by
      rw [FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v (r + t + 1)]
      exact k.property
    dsimp only
    rw [adelicAt_mul, ← mul_assoc, twisted, twisted,
      heightPower_mul_compact s _ _ (adelicAt_mem_standardCompact v hk)]
    exact congrArg (· * _) (hS.1 v hv k.val hk _)
  · intro L x
    refine (he L x).trans ?_
    exact (congrArg (· * blockSwapLocalCoefficient v s M p (L 0) (L 1))
      (levFactor_twoBlockLine v r t s L)).trans (mul_assoc _ _ _)
  · rw [ha, hd]
    exact blockSwapLocalCoefficient_hecke v hp hv P Q hI hA hP hI' hA' hQ s M

end Langlands.Global.GeneralLinearResidual
