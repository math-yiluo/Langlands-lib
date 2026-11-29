import Langlands.Global.Factors.CuspidalNormPowerTwist
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof

/-!
# Unitary norm-power twists to the split centre

`CuspidalUnitaryNormPowerTwistStatement`: a cuspidal realization with unitary central character
becomes trivial on the split centre `A_(GL_(r+1))` after a twist by `‖·‖^(t i) ∘ det` for a real
`t`; the twisting character `‖·‖^(t i)` is unitary. `cuspidalUnitaryNormPowerTwist` proves it.
See the paired Markdown.
-/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Global

open NumberField PositiveRealTorus
open scoped NNReal
open Automorphic (CuspidalOperatorRealization OperatorRealization centralIdeleCharacter)
open CuspidalPairPoles
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace NormPowerTwist

variable {F : Type u} [Field F] [NumberField F]

/-- **Unitary twist to the split centre.** A cuspidal realization with unitary central
character becomes trivial on the split centre after a twist by `‖·‖^(t i) ∘ det` for a real
`t`. -/
theorem exists_unitaryNormPower_twist_isTrivialOnSplitCentre {r : ℕ}
    [CompactSpace (AdeleQuotient F)] (T : CuspidalOperatorRealization F r)
    (hT : HasUnitaryCentralCharacter T) :
    ∃ t : ℝ, IsTrivialOnSplitCentre
      (T.heckeDeterminantTwist (HeckeCharacter.normPower F ((t : ℂ) * Complex.I))) := by
  obtain ⟨l, hl⟩ := exists_normPower_twist_isTrivialOnSplitCentre T
  obtain ⟨ω, hωu, hω⟩ := hT
  obtain ⟨ω', hω'u, hω'⟩ := cuspidalSplitCentreUnitaryCentralCharacter F r _ hl
  have hc : (T.heckeDeterminantTwist (HeckeCharacter.normPower F (-l))).HasCentralCharacter
      (HeckeCharacter.normPower F (-l) ^ (r + 1) * ω) := by
    change (T.realization.heckeDeterminantTwist _).toFiniteRealization.HasCentralCharacter _
    rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
    exact T.realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter _ ω hω
  have huniq : ω' = HeckeCharacter.normPower F (-l) ^ (r + 1) * ω :=
    ((T.heckeDeterminantTwist (HeckeCharacter.normPower F (-l))).realization.existsUnique_hasCentralCharacter
      (T.heckeDeterminantTwist (HeckeCharacter.normPower F (-l))).irreducible).unique hω' hc
  set a := PositiveRealIdeles.full F (PositiveRealTorus.expUnit 1)
  have h1 := hω'u (ideleClassMap F a)
  have hωa := hωu (ideleClassMap F a)
  have hN := normPower_full_expUnit (F := F) (-l) 1
  have hval : ((ω' (ideleClassMap F a) : ℂˣ) : ℂ) =
      ((centralIdeleCharacter F (HeckeCharacter.normPower F (-l)) a : ℂˣ) : ℂ) ^ (r + 1) *
        ((ω (ideleClassMap F a) : ℂˣ) : ℂ) := by
    rw [huniq, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val]
    rfl
  rw [hval, norm_mul, hωa, mul_one, norm_pow, hN, Complex.norm_exp] at h1
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hexp : Real.exp ((-l * (((Module.finrank ℚ F : ℝ) * 1 : ℝ) : ℂ)).re) = 1 := by
    have hpos : 0 < Real.exp ((-l * (((Module.finrank ℚ F : ℝ) * 1 : ℝ) : ℂ)).re) :=
      Real.exp_pos _
    exact (pow_eq_one_iff_of_nonneg hpos.le (Nat.succ_ne_zero r)).mp h1
  have hre : l.re = 0 := by
    rw [Real.exp_eq_one_iff] at hexp
    simp only [mul_one, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero] at hexp
    have := mul_eq_zero.mp hexp
    rcases this with h | h
    · linarith
    · exact absurd h hd.ne'
  refine ⟨-l.im, ?_⟩
  have hl' : ((-l.im : ℝ) : ℂ) * Complex.I = -l := by
    apply Complex.ext <;> simp [hre]
  rw [hl']
  exact hl

/-- A purely imaginary power of the idelic norm is unitary. -/
theorem norm_normPower_ofReal_mul_I (t : ℝ) (a : IdeleClasses F) :
    ‖(HeckeCharacter.normPower F ((t : ℂ) * Complex.I) a : ℂ)‖ = 1 := by
  rw [HeckeCharacter.normPower_apply, Complex.norm_exp]
  simp

end NormPowerTwist

/-- **Unitary norm-power twists to the split centre.** Let `T` be a cuspidal operator
realization of `GL_(r+1)` over a number field `F` with compact adele quotient, with unitary
central character. Then there is a real `t` such that the twist of `T` by `‖·‖^(t i) ∘ det`
(`HeckeCharacter.normPower F (t i)`) is trivial on the split centre `A_(GL_(r+1))`
(`CuspidalPairPoles.IsTrivialOnSplitCentre`), and `‖·‖^(t i)` is unitary. -/
def CuspidalUnitaryNormPowerTwistStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (T : CuspidalOperatorRealization F r), HasUnitaryCentralCharacter T →
    ∃ t : ℝ, (∀ a, ‖(HeckeCharacter.normPower F ((t : ℂ) * Complex.I) a : ℂ)‖ = 1) ∧
      IsTrivialOnSplitCentre
        (T.heckeDeterminantTwist (HeckeCharacter.normPower F ((t : ℂ) * Complex.I)))

/-- Proof of `CuspidalUnitaryNormPowerTwistStatement`. -/
theorem cuspidalUnitaryNormPowerTwist : CuspidalUnitaryNormPowerTwistStatement.{u} := by
  intro F _ _ _ r T hT
  obtain ⟨t, ht⟩ := NormPowerTwist.exists_unitaryNormPower_twist_isTrivialOnSplitCentre T hT
  exact ⟨t, NormPowerTwist.norm_normPower_ofReal_mul_I t, ht⟩

end Langlands.Global
