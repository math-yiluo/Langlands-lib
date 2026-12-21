import Langlands.Endoscopy.SL2Residual
import Langlands.Endoscopy.SL2QuadraticSplitProof
import Langlands.Representation.Filtration.FunctorLengthTwoDetection
import Langlands.AllField.Group.GL.UnramifiedCharacterSupplement
import Langlands.LocalField.CharZeroPadicRealization

/-! # The unramified quadratic example in rank one -/

noncomputable section

open Langlands.HarmonicAnalysis ValuativeRel

namespace Langlands.Endoscopy.SL2

universe u

variable (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

/-- The unramified character taking the value `-1` on a uniformizer. -/
def valuationSign : Quasicharacter F :=
  (LocalFieldData.ofInstances F).unramifiedCharacterContinuous (-1)

theorem valuationSign_apply (a : Fˣ) :
    valuationSign F a = (-1 : ℂˣ) ^ (LocalFieldData.ofInstances F).ord (a : F) := rfl

theorem valuationSign_ne_one : valuationSign F ≠ 1 := by
  intro h
  let T := LocalFieldData.ofInstances F
  have he : valuationSign F T.uniformizerUnit = 1 := by rw [h]; rfl
  rw [valuationSign_apply, T.uniformizerUnit_val, T.ord_uniformizer, zpow_one] at he
  have he' := congrArg (fun x : ℂˣ => (x : ℂ)) he
  norm_num at he'

theorem valuationSign_sq : valuationSign F ^ 2 = 1 := by
  ext a : 1
  rw [pow_two]
  change valuationSign F a * valuationSign F a = 1
  rw [← pow_two, valuationSign_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    neg_one_sq, one_zpow]

theorem padic_three_odd : ringChar 𝓀[ℚ_[3]] ≠ 2 := by
  intro h
  have hnd : ¬CharZeroLocalField.residueChar ℚ_[3] ∣ 3 := by
    rw [CharZeroLocalField.residueChar, h]
    decide
  exact (Padic.valuation_p_lt_one (valuation ℚ_[3])).ne
    (CharZeroLocalField.valuation_natCast_eq_one ℚ_[3] hnd)

variable [CharZero F]

/-- The full Jacquet module has two copies of the rank-zero unit, while each
of two inequivalent irreducible summands has just one. -/
theorem quadratic_pureJacquet (ho : ringChar 𝓀[F] ≠ 2)
    (χ : Quasicharacter F) (hn : χ ≠ 1) (h2 : χ ^ 2 = 1) :
    let r := spZeroUnit F
    IsPureJacquet (principalSeries χ 0) χ (r.prod r) ∧
    ∃ V W : Subrepresentation (principalSeries χ 0), IsCompl V W ∧
      V.toRepresentation.IsIrreducible ∧ W.toRepresentation.IsIrreducible ∧
      (∀ f : V.toRepresentation.IntertwiningMap W.toRepresentation, f = 0) ∧
      IsPureJacquet V.toRepresentation χ r ∧ IsPureJacquet W.toRepresentation χ r ∧
      ¬IsPureJacquet V.toRepresentation χ (r.prod r) ∧
      ¬IsPureJacquet W.toRepresentation χ (r.prod r) := by
  refine (quadraticSplit F ho χ hn h2).elim fun V hV' => hV'.elim fun W hVW => ?_
  have hV := hVW.2.1
  have hW := hVW.2.2.1
  have hv := FunctorLengthTwo.ne_bot_of_isIrreducible (K := V) hV
  have hw := FunctorLengthTwo.ne_bot_of_isIrreducible (K := W) hW
  have h := pureJacquet_of_isCompl hVW.1 hv hw
  have hr := spZeroUnit_irreducible F
  exact ⟨h.1, V, W, hVW.1, hV, hW, hVW.2.2.2.1, h.2.1, h.2.2,
    h.2.1.not_double _ hr, h.2.2.not_double _ hr⟩

/-- In the principal series of the valuation sign on `ℚ_[3]`, there is an
irreducible summand with the rank-zero unit and without double multiplicity. -/
theorem padic_three_single :
    let χ := valuationSign ℚ_[3]
    let r := spZeroUnit ℚ_[3]
    ∃ V W : Subrepresentation (principalSeries χ 0), IsCompl V W ∧
      V.toRepresentation.IsIrreducible ∧ W.toRepresentation.IsIrreducible ∧
      IsPureJacquet V.toRepresentation χ r ∧ ¬IsPureJacquet V.toRepresentation χ (r.prod r) := by
  have hI := quadratic_pureJacquet ℚ_[3] padic_three_odd _
    (valuationSign_ne_one _) (valuationSign_sq _)
  refine hI.2.elim fun V hV => hV.elim fun W h => ?_
  exact ⟨V, W, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

end Langlands.Endoscopy.SL2
