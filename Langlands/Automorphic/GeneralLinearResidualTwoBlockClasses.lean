import Langlands.Automorphic.GeneralLinearResidualSpehConstituentStatement
import Langlands.Automorphic.CuspidalOperatorUnitaryMultiplicityOneReduction
import Langlands.Global.GeneralLinearResidualBlockSwapLocalShift

/-! # The cuspidal classes on the two-block residual line -/

noncomputable section

open NumberField TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global GeneralLinearResidual CuspidalPairEisenstein
open Langlands.GroupScheme.GeneralLinear (parabolicBlockCharacter)

/-- The centred determinant exponents with difference `z`, for blocks of
sizes `r + 1` and `t + 1` in that order. -/
def blockSwapLineExponent (r t : ℕ) (z : ℂ) (i : Fin 2) : ℂ :=
  if i = 0 then z * (((t + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ))
  else z * (-(((r + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ)))

theorem blockSwapLineExponent_spec (r t : ℕ) (z : ℂ) :
    blockSwapLineExponent r t z 0 - blockSwapLineExponent r t z 1 = z ∧
      ((r + 1 : ℕ) : ℂ) * blockSwapLineExponent r t z 0 +
        ((t + 1 : ℕ) : ℂ) * blockSwapLineExponent r t z 1 = 0 := by
  have hn : ((r + t + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show r + t + 2 ≠ 0 by omega)
  simp only [blockSwapLineExponent, ite_true, one_ne_zero, ite_false]
  constructor <;> field_simp <;> push_cast <;> ring

theorem smul_lineParameter_eq_blockSwapLineExponent (F : Type) [Field F] [NumberField F]
    (r t : ℕ) (z : ℂ) :
    z • lineParameter F r t =
      blockSwapLineExponent r t z 0 ⊗ₜ[ℤ]
        parabolicBlockCharacter (blockShape r t) (CommRingCat.of F) (firstBlock r t) +
      blockSwapLineExponent r t z 1 ⊗ₜ[ℤ]
        parabolicBlockCharacter (blockShape r t) (CommRingCat.of F) (secondBlock r t) := by
  simp [lineParameter, blockSwapLineExponent, smul_add, TensorProduct.smul_tmul']

theorem blockSwapLineExponent_one_self (r : ℕ) (i : Fin 2) :
    blockSwapLineExponent r r 1 i = ((2 : ℕ) + 1 : ℂ) / 2 - ((i : ℕ) + 1 : ℂ) := by
  have h : ((r + 1 : ℕ) : ℂ) / ((r + r + 2 : ℕ) : ℂ) = 1 / 2 := by
    have hn : ((r + r + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show r + r + 2 ≠ 0 by omega)
    field_simp
    push_cast
    ring
  push_cast at h
  fin_cases i <;> norm_num [blockSwapLineExponent, h]

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}

/-- The ordered cuspidal classes obtained by twisting the actual two inducing
realizations by the two determinant exponents of `z • lineParameter F r t`. -/
def blockSwapLineClass (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) (z : ℂ) (i : Fin 2) : PositiveRankCuspidalClass F :=
  let χ := HeckeCharacter.normPower F (blockSwapLineExponent r t z i)
  if i = 0 then ⟨r, (T.heckeDeterminantTwist χ).isoClass⟩
  else ⟨t, ((dualRealization T').heckeDeterminantTwist χ).isoClass⟩

variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

theorem blockSwapLineClass_one_of_selfPair (hp : IsBlockSwapSelfPair T T') (i : Fin 2) :
    blockSwapLineClass T T' 1 i =
      (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 i)).isoClass⟩ :
        PositiveRankCuspidalClass F) := by
  obtain ⟨hrt, he⟩ := hp
  subst t
  obtain ⟨e⟩ := he
  let χ := spehBlockCharacter F 2 i
  have hχ : HeckeCharacter.normPower F (blockSwapLineExponent r r 1 i) = χ :=
    congrArg (HeckeCharacter.normPower F) (blockSwapLineExponent_one_self r i)
  have heq : ((dualRealization T').heckeDeterminantTwist χ).isoClass =
      (T.heckeDeterminantTwist χ).isoClass :=
    (CuspidalOperatorRealization.isoClass_eq_iff _ _).mpr
      ⟨OperatorRealization.Equivalence.heckeDeterminantTwist e.symm χ⟩
  simp only [blockSwapLineClass, hχ, heq, ite_self]
  rfl

/-- A nonzero scalar residue in a Gram shift with the self-pair condition
forces the entire multiset at the pole to have the length-two Speh shape. -/
theorem blockSwapLineClass_multiset_of_residue
    {f M : ℂ → ℂ} {s : ℝ} (h : HasBlockSwapGramShift f M (IsBlockSwapSelfPair T T') s)
    (hne : rightHalfPlanePoleNumerator M 1 ≠ 0) :
    r = t ∧ Finset.univ.val.map (blockSwapLineClass T T' 1) =
      Finset.univ.val.map (fun i : Fin 2 =>
        (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 i)).isoClass⟩ :
          PositiveRankCuspidalClass F)) := by
  have hp := not_not.mp (mt h.2.1 hne)
  exact ⟨hp.choose, congrArg (fun g : Fin 2 → PositiveRankCuspidalClass F => Finset.univ.val.map g)
    (funext (blockSwapLineClass_one_of_selfPair hp))⟩

end Langlands.Automorphic.DiscreteHeckeIsolation
