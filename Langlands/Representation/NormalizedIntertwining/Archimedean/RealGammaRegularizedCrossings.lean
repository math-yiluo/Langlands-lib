import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairGammaDivisors
import Langlands.Representation.Archimedean.RealRegularizedCrossingSymbols

/-! Entire Frobenius maps obtained by multiplying each generic symbol by its shifted
reciprocal real Gamma factor. -/

noncomputable section

open scoped Classical Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterInducedPushforward RealCharacterPair RealCharacterPairReducible
open RealBlockMultiplier RealBlockFrobeniusMap RealBlockMultiplierAnalytic
open RealInducedSwapRegularizedFamily RealInducedSwapRegularization RealRegularizedCrossingSymbols
open Filter

private def gammaMultiplierFactor (ν : ℂ) (ε : ℤ) (z : ℂ) : ℂ :=
  let a := ν + (ε : ℂ) + 1
  match choice ν ε with
  | none => gammaReal.denominator (a + z)
  | some _ => dslope gammaReal.denominator a (a + z)

/-- On the source parity class `Even (j - ε)`, the entire extension of the generic
multiplier times the shifted reciprocal real Gamma factor. The other modes give zero. -/
def realGammaRegularizedMultiplier (ν : ℂ) (ε : ℤ) (j : ℤ) : ℂ :=
  gammaMultiplierFactor ν ε 0 * multiplier ν ε (choice ν ε) 0 j

private theorem factor_entire (ν : ℂ) (ε : ℤ) :
    Differentiable ℂ (gammaMultiplierFactor ν ε) := by
  unfold gammaMultiplierFactor
  dsimp only
  cases choice ν ε with
  | none => exact gammaReal.entire.comp (differentiable_id.const_add _)
  | some r =>
      have h : Differentiable ℂ (dslope gammaReal.denominator (ν + (ε : ℂ) + 1)) := by
        rw [← differentiableOn_univ]
        exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr gammaReal.entire.differentiableOn
      exact h.comp (differentiable_id.const_add _)

private theorem factor_mul_pow (ν : ℂ) (ε : ℤ) (z : ℂ) :
    z ^ order (choice ν ε) * gammaMultiplierFactor ν ε z =
      gammaReal.denominator (ν + (ε : ℂ) + 1 + z) := by
  unfold gammaMultiplierFactor
  dsimp only
  have h := validChoice ν ε
  cases hc : choice ν ε with
  | none => simp [order]
  | some r =>
      have harg : ν + (ε : ℂ) + 1 = -(2 * (r : ℂ)) := by
        rw [hc] at h
        change ν = -((ε : ℂ) + 2 * r + 1) at h
        linear_combination h
      have hp := (gammaReal_isPole _).mpr ⟨r, harg⟩
      simpa only [order, pow_one, add_sub_cancel_left, smul_eq_mul] using
        sub_smul_dslope_of_zero (f := gammaReal.denominator) hp (ν + (ε : ℂ) + 1 + z)

private theorem choice_none_of_generic {ν : ℂ} {ε : ℤ} (h : IsGenericParameter ν ε) :
    choice ν ε = none := by
  unfold choice
  split_ifs with hp
  · obtain ⟨r, hr⟩ := hp
    exact (h.2 r hr).elim
  · rfl

/-- At generic parameters the regularized symbol is the generic multiplier times the
shifted reciprocal Gamma factor on the source parity class. -/
theorem realGammaRegularizedMultiplier_eq_of_generic {ν : ℂ} {ε j : ℤ}
    (hg : IsGenericParameter ν ε) (hj : Even (j - ε)) :
    realGammaRegularizedMultiplier ν ε j =
      gammaReal.denominator (ν + (ε : ℂ) + 1) * genericMultiplier ν ε j := by
  simp [realGammaRegularizedMultiplier, gammaMultiplierFactor, choice_none_of_generic hg,
    multiplier, parityRestrict_of_even _ hj]

/-- Every Fourier mode of the Gamma-regularized symbol is entire. -/
theorem differentiable_realGammaRegularizedMultiplier (ε : ℤ) (j : ℤ) :
    Differentiable ℂ (fun ν => realGammaRegularizedMultiplier ν ε j) := by
  intro ν
  suffices h : AnalyticAt ℂ (fun z => realGammaRegularizedMultiplier (ν + z) ε j) 0 by
    have this := h.fun_comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self ν)
    have heq (z : ℂ) : ν + (z - ν) = z := by ring
    simpa only [Pi.sub_apply, id_eq, heq] using this.differentiableAt
  have ha := ((factor_entire ν ε).analyticAt 0).fun_mul (multiplier_analytic (validChoice ν ε) j)
  apply ha.congr
  filter_upwards [eventually_generic ν ε (b := 1) one_ne_zero] with z hgen
  by_cases hz : z = 0
  · subst z
    simp [realGammaRegularizedMultiplier]
  have hg : IsGenericParameter (ν + z) ε := by simpa only [one_mul] using hgen hz
  by_cases hj : Even (j - ε)
  · rw [realGammaRegularizedMultiplier_eq_of_generic hg hj,
      multiplier_eq_scaled_generic (validChoice ν ε) hz hj,
      show ν + z + (ε : ℂ) + 1 = ν + (ε : ℂ) + 1 + z by ring, ← factor_mul_pow ν ε z]
    ring
  · simp [realGammaRegularizedMultiplier, multiplier, parityRestrict, hj]

theorem realGammaRegularizedMultiplier_symmetric (ν : ℂ) {ε : ℤ} (hε : ε = 0 ∨ ε = 1) :
    IsSymmetric ε ((-1) ^ ε.natAbs) (realGammaRegularizedMultiplier ν ε) := by
  intro j hj
  unfold realGammaRegularizedMultiplier
  rw [multiplier_symmetric ν hε (choice ν ε) 0 j hj]
  ring

theorem realGammaRegularizedMultiplier_recurrent (ν : ℂ) {ε : ℤ} (hε : ε = 0 ∨ ε = 1) :
    IsRecurrent (ν + 1) ε (realGammaRegularizedMultiplier ν ε) := by
  intro j hj
  have hr := multiplier_recurrent hε (validChoice ν ε) j hj
  unfold realGammaRegularizedMultiplier
  linear_combination gammaMultiplierFactor ν ε 0 * hr

/-- A shifted character crossing with the entire Gamma-regularized symbol. -/
def realGammaRegularizedCrossing (x y : RealCharacterData) (z : ℂ) :
    RealInducedSwapShifted.Crossing x y z where
  μ := realGammaRegularizedMultiplier (x.exponent - y.exponent + z) (pairParity y x)
  symm := realGammaRegularizedMultiplier_symmetric _ (pairParity_eq y x)
  recurrent := by
    rw [show x.exponent - y.exponent + 1 + z = x.exponent - y.exponent + z + 1 by ring]
    exact realGammaRegularizedMultiplier_recurrent _ (pairParity_eq y x)

open RealInducedSwapIntegralNormalization RealInducedSwapCancellation in
/-- At a positive numerator root the entire multiplier retains the finite cutoff. -/
theorem realGammaRegularizedMultiplier_finite {t ε : ℤ} (hε : ε = 0 ∨ ε = 1)
    (ht : 0 < t) (hpar : (t + ε) % 2 = 1) :
    FiniteModes t.toNat (realGammaRegularizedMultiplier (t : ℂ) ε) := by
  have hn : choice (t : ℂ) ε = none := by
    unfold choice
    split_ifs with h
    · obtain ⟨r, hr⟩ := h
      have hr' : t = -(ε + 2 * (r : ℤ) + 1) := by exact_mod_cast hr
      omega
    · rfl
  intro j hj
  have hm := integerChoice_finite hε ht hpar j hj
  rw [integerChoice_eq_none_of_positive hε ht] at hm
  rw [realGammaRegularizedMultiplier, hn, hm, mul_zero]

section Crossing

private theorem gammaCrossingData {n : ℕ} (pre post : List RealBlock) (x y : RealCharacterData)
    (hr : realRank (pre ++ .character x :: .character y :: post) = n) (z : ℂ) :
    IsBlockFrobData n (pre ++ .character x :: .character y :: post)
      (pre ++ .character y :: .character x :: post) (realRank pre)
      (pairParity y x) (sigma0 y x)
      (realGammaRegularizedMultiplier (x.exponent - y.exponent + z) (pairParity y x)) := by
  simpa only [dc, mid_pair] using
    (data_swap (c := y) (d := x)
      (by simpa only [mid_pair] using realRank_dc_mid hr)
      (realGammaRegularizedMultiplier_symmetric (x.exponent - y.exponent + z) (pairParity_eq y x)))

end Crossing

namespace RealInducedPairGammaMap

open RealInducedSwapGeneric RealInducedSwapInverse RealKTypeCount

variable (d e : ComplexCharacterData)

private theorem gammaBC (z : ℂ) : IsBlockFrobData 4 (expanded d e) (crossed d e) 1
    (pairParity (chA e) (chB d)) (sigma0 (chA e) (chB d))
    (realGammaRegularizedMultiplier ((chB d).exponent - (chA e).exponent + z)
      (pairParity (chA e) (chB d))) :=
  gammaCrossingData [.character (chA d)] [.character (chB e)] (chB d) (chA e) rfl z

private theorem gammaAC (z : ℂ) : IsBlockFrobData 4 (crossed d e) (movedLeft d e) 0
    (pairParity (chA e) (chA d)) (sigma0 (chA e) (chA d))
    (realGammaRegularizedMultiplier ((chA d).exponent - (chA e).exponent + z)
      (pairParity (chA e) (chA d))) :=
  gammaCrossingData [] [.character (chB d), .character (chB e)] (chA d) (chA e) rfl z

private theorem gammaBD (z : ℂ) : IsBlockFrobData 4 (movedLeft d e) (middle d e) 2
    (pairParity (chB e) (chB d)) (sigma0 (chB e) (chB d))
    (realGammaRegularizedMultiplier ((chB d).exponent - (chB e).exponent + z)
      (pairParity (chB e) (chB d))) :=
  gammaCrossingData [.character (chA e), .character (chA d)] [] (chB d) (chB e) rfl z

private theorem gammaAD (z : ℂ) : IsBlockFrobData 4 (middle d e) (expanded e d) 1
    (pairParity (chB e) (chA d)) (sigma0 (chB e) (chA d))
    (realGammaRegularizedMultiplier ((chA d).exponent - (chB e).exponent + z)
      (pairParity (chB e) (chA d))) :=
  gammaCrossingData [.character (chA e)] [.character (chB d)] (chA d) (chB e) rfl z

/-- The four Gamma-regularized Frobenius operators applied to the source induction space. -/
def entireMap (z : ℂ) : KF 4 (source d e) →ₗ[ℂ] KF 4 (expanded e d) :=
  blockFrobMap (gammaAD d e z) ∘ₗ blockFrobMap (gammaBD d e z) ∘ₗ
    blockFrobMap (gammaAC d e z) ∘ₗ blockFrobMap (gammaBC d e z) ∘ₗ
    Submodule.inclusion (source_le_expanded d e)

theorem entireMap_analytic (z₀ : ℂ) (f : KF 4 (source d e)) :
    IsWeaklyAnalyticAt (fun z => entireMap d e z f) z₀ := by
  let f' := Submodule.inclusion (source_le_expanded d e) f
  obtain ⟨N, hN⟩ := exists_mem_layer_degreeLE
    (fun _ hf => hf.1 : realStandardModule 4 (expanded d e) ≤
      principalSeries ℝ 4 (realPositionCharacter (expanded d e))) f'
  have hγ (x y : RealCharacterData) (j : ℤ) : AnalyticAt ℂ
      (fun z => realGammaRegularizedMultiplier (x.exponent - y.exponent + z) (pairParity y x) j) z₀ :=
    ((differentiable_realGammaRegularizedMultiplier (pairParity y x) j).comp
      (differentiable_id.const_add _)).analyticAt z₀
  have hbc := weaklyAnalyticAt_blockFrobMap (gammaBC d e) (fun _ => hN)
    (IsWeaklyAnalyticAt.const f' z₀) (hγ (chB d) (chA e))
  have mBC z := mem_layer_blockFrobMap (gammaBC d e z) hN
  have hac := weaklyAnalyticAt_blockFrobMap (gammaAC d e) mBC hbc (hγ (chA d) (chA e))
  have mAC z := mem_layer_blockFrobMap (gammaAC d e z) (mBC z)
  have hbd := weaklyAnalyticAt_blockFrobMap (gammaBD d e) mAC hac (hγ (chB d) (chB e))
  have mBD z := mem_layer_blockFrobMap (gammaBD d e z) (mAC z)
  exact weaklyAnalyticAt_blockFrobMap (gammaAD d e) mBD hbd (hγ (chA d) (chB e))

/-- The entire map recovers the shifted-Gamma product times the generic composite. -/
theorem entireMap_eq_generic {z : ℂ} (hg : IsGenericShift d e z) :
    entireMap d e z = realInducedPairReciprocalGamma d e 1 z •
      RealInducedSwapShifted.rawMap d e (genericFourCrossings hg) := by
  let D (x y : RealCharacterData) :=
    gammaReal.denominator (x.exponent - y.exponent + z + (pairParity y x : ℂ) + 1)
  have hbc := blockFrobMap_eq_smul_of_eq_on_parity (gammaBC d e z)
    (RealInducedSwapShifted.dataBC d e (genericFourCrossings hg)) (a := D (chB d) (chA e))
    (fun _ hj => realGammaRegularizedMultiplier_eq_of_generic hg.1 hj)
  have hac := blockFrobMap_eq_smul_of_eq_on_parity (gammaAC d e z)
    (RealInducedSwapShifted.dataAC d e (genericFourCrossings hg)) (a := D (chA d) (chA e))
    (fun _ hj => realGammaRegularizedMultiplier_eq_of_generic hg.2.1 hj)
  have hbd := blockFrobMap_eq_smul_of_eq_on_parity (gammaBD d e z)
    (RealInducedSwapShifted.dataBD d e (genericFourCrossings hg)) (a := D (chB d) (chB e))
    (fun _ hj => realGammaRegularizedMultiplier_eq_of_generic hg.2.2.1 hj)
  have had := blockFrobMap_eq_smul_of_eq_on_parity (gammaAD d e z)
    (RealInducedSwapShifted.dataAD d e (genericFourCrossings hg)) (a := D (chA d) (chB e))
    (fun _ hj => realGammaRegularizedMultiplier_eq_of_generic hg.2.2.2 hj)
  ext f : 1
  simp only [entireMap, RealInducedSwapShifted.rawMap, LinearMap.comp_apply, hbc, hac, hbd, had,
    LinearMap.smul_apply, map_smul, smul_smul]
  congr 1
  have harg (x y : RealCharacterData) : D x y =
      gammaReal.denominator (realCharacterGammaArgument x y + 1 + z) := by
    dsimp [D, realCharacterGammaArgument]
    congr 1
    ring
  simp [realInducedPairReciprocalGamma, Fin.prod_univ_four, realInducedPairGammaArguments, harg]

end RealInducedPairGammaMap
end Langlands.NormalizedIntertwining.Archimedean
