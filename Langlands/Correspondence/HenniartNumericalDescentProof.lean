import Langlands.Correspondence.HenniartCyclicTowerProof
import Langlands.Correspondence.HenniartDescentStepProof
import Langlands.Correspondence.HenniartNumericalBaseCaseProof
import Langlands.Correspondence.HenniartNumericalConductorStrata

/-! # Conditional descent for Henniart's numerical correspondence -/

set_option autoImplicit false

namespace Langlands.Henniart

open Correspondence Numerical

universe uK uW uV

private theorem surjectiveBelowRank_of_counts (N : ℕ)
    (hCounts : ∀ (p : ℕ) [Fact p.Prime] (K : PadicField.{uK} p) (x : ℝ),
      CountsAgreeUpToSlope.{uK, uW, uV} K x N) :
    SurjectiveBelowRank.{uK, uW, uV} (N + 1) := by
  intro p _ K k hk φ hφ π
  obtain ⟨a, ha⟩ := exists_supercuspidalConductor K π
  let s := a - (k + 1)
  have hRank : 1 ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
  have hSlope : (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (s : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg s) hRank
  exact (refinedStrata.{uK, uW, uV}.2 p K (s : ℝ) N).1 (hCounts p K s)
    k (Nat.lt_succ_iff.mp hk) φ hφ π s ⟨a, ha, rfl⟩ hSlope

/-- The five premises of numerical descent give the refined counts, surjectivity
of numerical injections, and the finite equal orbit counts by exact conductor. -/
theorem numericalDescent : NumericalDescentStatement.{uK, uW, uV} := by
  intro hI1 hLD hI4 hTwist hArtin
  have countsUpToRank (N : ℕ) :
      ∀ (p : ℕ) [Fact p.Prime] (K : PadicField.{uK} p) (x : ℝ),
        CountsAgreeUpToSlope.{uK, uW, uV} K x N := by
    induction N with
    | zero =>
      intro p _ K x k s f hk _
      omega
    | succ N ih =>
      have hLower := surjectiveBelowRank_of_counts N ih
      intro p _ K x
      by_cases hx : 0 ≤ x
      · have tower := cyclicTower.{uK} p K x hx
        clear hx
        have descend := descentStep.{uK, uW, uV} hTwist hArtin p
        induction tower with
        | last S y hy =>
          obtain ⟨φL, φM, Ch, hφ, hCh, hComp, hReflect⟩ := hI4 p S (N + 1) hLower
          have hTop := numericalBaseCase.{uK, uW, uV} hI1 hLD p S.top (N + 1)
            (fun k hk => ⟨φM k hk, (hφ k hk).2⟩) (S.herbrandPsi y) hy
          exact descend S (N + 1) φL φM Ch hφ hCh hComp hReflect y hTop
        | step S y _ ihTower =>
          obtain ⟨φL, φM, Ch, hφ, hCh, hComp, hReflect⟩ := hI4 p S (N + 1) hLower
          exact descend S (N + 1) φL φM Ch hφ hCh hComp hReflect y ihTower
      · intro k s _ _ hs
        have hRank : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hNonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        have hCutoff := mul_neg_of_pos_of_neg hRank (lt_of_not_ge hx)
        exact (hNonneg.not_gt (hs.trans_lt hCutoff)).elim
  have hSurj : NumericalSurjectivityStatement.{uK, uW, uV} := by
    intro p _ K k
    exact surjectiveBelowRank_of_counts (k + 1) (countsUpToRank (k + 1)) p K k
      (Nat.lt_succ_self _)
  refine ⟨fun p _ K x N => countsUpToRank N p K x, hSurj, ?_⟩
  intro p _ K k a
  have tower := cyclicTower.{uK} p K 0 le_rfl
  obtain ⟨S, rfl⟩ : ∃ S : CyclicPrimeStep.{uK} p, K = S.base := by
    cases tower <;> exact ⟨_, rfl⟩
  have hLower : SurjectiveBelowRank.{uK, uW, uV} (k + 1) :=
    fun q _ L j _ => hSurj q L j
  obtain ⟨φL, _, _, hφ, -⟩ := hI4 p S (k + 1) hLower
  have hInjection := (hφ k le_rfl).1
  have hSurjective := hSurj p S.base k (φL k le_rfl) hInjection
  let e := conductorOrbitEquiv S.base hInjection hSurjective (hArtin p S.base k) a
  have hFinite := supercuspidalOrbitStratumFiniteness.{uK, uV} p S.base k a
  exact ⟨e.finite_iff.mpr hFinite, hFinite, Set.ncard_congr' e⟩

end Langlands.Henniart
