import Langlands.Representation.NormalizedIntertwining.Archimedean.RealGammaRegularizedCrossings

/-! Entire mixed-size crossings and the residue cancellation in the closed half-plane. -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean
namespace RealMixedPairGammaMap

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterPair RealCharacterPairReducible
open RealBlockMultiplier RealBlockFrobeniusMap RealBlockMultiplierAnalytic
open RealInducedSwapShifted (inducedFirst_landing characterFirst_landing)
open RealInducedSwapGeneric (pairParity_comm)
open RealKTypeCount RealInducedSwapCancellation

set_option backward.isDefEq.respectTransparency false

variable (c : RealCharacterData) (d : ComplexCharacterData)

private theorem parity_B : pairParity c (chB d) = (c.parity.val : ℤ) := by
  rw [pairParity_comm, pairParity_chB_c, zero_add, Nat.mod_eq_of_lt c.parity.isLt]

private abbrev symbol (x y : RealCharacterData) (z : ℂ) : ℤ → ℂ :=
  realGammaRegularizedMultiplier (x.exponent - y.exponent + z) (pairParity y x)

theorem inducedFirst_dataB (z : ℂ) : IsBlockFrobData 3 (lDC c d) (lM c d) 1
    (c.parity.val : ℤ) ((-1) ^ c.parity.val) (symbol (chB d) c z) := by
  apply dataA1 c d rfl
  have h := (realGammaRegularizedCrossing (chB d) c z).symm
  change IsSymmetric (pairParity c (chB d)) ((-1) ^ (pairParity c (chB d)).natAbs)
    (symbol (chB d) c z) at h
  simpa only [parity_B c d, Int.natAbs_natCast] using h

theorem inducedFirst_dataA (z : ℂ) : IsBlockFrobData 3 (lM c d) (lP c d) 0
    (pairParity c (chA d)) (sigma0 c (chA d)) (symbol (chA d) c z) :=
  dataA0 c d (realGammaRegularizedCrossing (chA d) c z).symm

theorem characterFirst_dataA (z : ℂ) : IsBlockFrobData 3 (lCD c d) (lM c d) 0
    (pairParity c (chA d)) (sigma0 c (chA d)) (symbol c (chA d) z) := by
  have h := (realGammaRegularizedCrossing c (chA d) z).symm
  change IsSymmetric (pairParity (chA d) c) (sigma0 (chA d) c) (symbol c (chA d) z) at h
  exact dataB0 c d (by simpa only [sigma0, pairParity_comm (chA d) c] using h)

theorem characterFirst_dataB (z : ℂ) : IsBlockFrobData 3 (lM c d) (lQ c d) 1
    (pairParity (chB d) c) (sigma0 (chB d) c) (symbol c (chB d) z) :=
  dataB1 c d (realGammaRegularizedCrossing c (chB d) z).symm

/-- The two entire crossings moving the induced block to the right of a character. -/
def inducedFirst (z : ℂ) : KF 3 (lDC c d) →ₗ[ℂ] KF 3 (lP c d) :=
  blockFrobMap (inducedFirst_dataA c d z) ∘ₗ blockFrobMap (inducedFirst_dataB c d z)

/-- The two entire crossings moving the character to the right of the induced block. -/
def characterFirst (z : ℂ) : KF 3 (lCD c d) →ₗ[ℂ] KF 3 (lQ c d) :=
  blockFrobMap (characterFirst_dataB c d z) ∘ₗ blockFrobMap (characterFirst_dataA c d z)

private theorem symbol_analytic (x y : RealCharacterData) (w : ℂ) (j : ℤ) :
    AnalyticAt ℂ (fun z => symbol x y z j) w :=
  ((differentiable_realGammaRegularizedMultiplier _ j).comp
    (differentiable_id.const_add _)).analyticAt w

theorem inducedFirst_analytic (w : ℂ) (f : KF 3 (lDC c d)) :
    IsWeaklyAnalyticAt (fun z => inducedFirst c d z f) w := by
  obtain ⟨N, hN⟩ := exists_mem_layer_degreeLE
    (fun _ hf => hf.1 : realStandardModule 3 (lDC c d) ≤
      principalSeries ℝ 3 (realPositionCharacter (lDC c d))) f
  have hB := weaklyAnalyticAt_blockFrobMap (inducedFirst_dataB c d) (fun _ => hN)
    (IsWeaklyAnalyticAt.const f w) (symbol_analytic (chB d) c w)
  exact weaklyAnalyticAt_blockFrobMap (inducedFirst_dataA c d)
    (fun z => mem_layer_blockFrobMap (inducedFirst_dataB c d z) hN) hB (symbol_analytic (chA d) c w)

theorem characterFirst_analytic (w : ℂ) (f : KF 3 (lCD c d)) :
    IsWeaklyAnalyticAt (fun z => characterFirst c d z f) w := by
  obtain ⟨N, hN⟩ := exists_mem_layer_degreeLE
    (fun _ hf => hf.1 : realStandardModule 3 (lCD c d) ≤
      principalSeries ℝ 3 (realPositionCharacter (lCD c d))) f
  have hA := weaklyAnalyticAt_blockFrobMap (characterFirst_dataA c d) (fun _ => hN)
    (IsWeaklyAnalyticAt.const f w) (symbol_analytic c (chA d) w)
  exact weaklyAnalyticAt_blockFrobMap (characterFirst_dataB c d)
    (fun z => mem_layer_blockFrobMap (characterFirst_dataA c d z) hN) hA (symbol_analytic c (chB d) w)

/-- The two crossings land in the induced module contained in the expanded target. -/
theorem inducedFirst_mem (z : ℂ) (f : KF 3 (lDC c d)) :
    (inducedFirst c d z f).val ∈ KF 3 (lCD c d) := by
  let H := blockFrobMap (inducedFirst_dataB c d z) f
  let U := inducedFirst c d z f
  apply mem_lCD c d U
  have hB (g : Langlands.GeneralLinear 3 ℝ) (hg : g ∈ unitaryCompact ℝ 3) (j : ℤ) :=
    blockFourierCoefficient_blockFrobMap (inducedFirst_dataB c d z) f hg j
  have hA (g : Langlands.GeneralLinear 3 ℝ) (hg : g ∈ unitaryCompact ℝ 3) (j : ℤ) :=
    blockFourierCoefficient_blockFrobMap (inducedFirst_dataA c d z) H hg j
  simpa only [Int.abs_eq_natAbs] using inducedFirst_landing c d
    (realGammaRegularizedCrossing (chB d) c z) (realGammaRegularizedCrossing (chA d) c z)
    f.val H.val U.val f.2 (contMDiff_of_mem_realStandardModule H.2.1).continuous
    (contMDiff_of_mem_realStandardModule U.2.1).continuous hB hA

/-- The two crossings land in the induced module contained in the expanded target. -/
theorem characterFirst_mem (z : ℂ) (f : KF 3 (lCD c d)) :
    (characterFirst c d z f).val ∈ KF 3 (lDC c d) := by
  let H := blockFrobMap (characterFirst_dataA c d z) f
  let U := characterFirst c d z f
  apply mem_lDC c d U
  have hA (g : Langlands.GeneralLinear 3 ℝ) (hg : g ∈ unitaryCompact ℝ 3) (j : ℤ) :=
    blockFourierCoefficient_blockFrobMap (characterFirst_dataA c d z) f hg j
  have hB (g : Langlands.GeneralLinear 3 ℝ) (hg : g ∈ unitaryCompact ℝ 3) (j : ℤ) :=
    blockFourierCoefficient_blockFrobMap (characterFirst_dataB c d z) H hg j
  simpa only [Int.abs_eq_natAbs] using characterFirst_landing c d
    (realGammaRegularizedCrossing c (chA d) z) (realGammaRegularizedCrossing c (chB d) z)
    f.val H.val U.val f.2 (contMDiff_of_mem_realStandardModule H.2.1).continuous
    (contMDiff_of_mem_realStandardModule U.2.1).continuous hA hB

private theorem second_finite_of_pole {ν : ℂ} {p a b : ℕ} (hp : 0 < p) (hb : b < 2)
    (hpar : (a + b + p) % 2 = 1) (hν : 0 ≤ (ν + (p : ℂ) / 2).re)
    (h : gammaReal.IsPole (ν + (a : ℂ))) :
    ∃ L : ℕ, L ≤ p ∧ FiniteModes L (realGammaRegularizedMultiplier (ν + p) (b : ℤ)) := by
  obtain ⟨r, hr⟩ := (gammaReal_isPole _).mp h
  let m := a + 2 * r
  have hm : ν = -(m : ℂ) := by
    dsimp [m]
    push_cast
    linear_combination hr
  have hmp : 2 * m ≤ p := by
    rw [hm, Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.div_ofNat_re,
      Complex.natCast_re] at hν
    have h' : (↑(2 * m : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast h'
  let L := p - m
  have hL : 0 < L := by dsimp [L]; omega
  have hLν : ν + p = ((L : ℤ) : ℂ) := by
    rw [hm, Int.cast_natCast, Nat.cast_sub (show m ≤ p by omega)]
    ring
  refine ⟨L, Nat.sub_le _ _, ?_⟩
  rw [hLν, ← Int.toNat_natCast L]
  apply realGammaRegularizedMultiplier_finite (by omega) (by exact_mod_cast hL)
  dsimp [L, m] at *
  omega

private theorem parity_A : pairParity c (chA d) = (((d.weight.natAbs + 1 + c.parity.val) % 2 : ℕ) : ℤ) := by
  rw [pairParity_c_chA]
  congr 1
  omega

/-- For a positive absolute induction weight and a nonnegative real block exponent
difference, a pole in the first unshifted character factor forces the induced-first
composite to vanish at zero shift. -/
theorem inducedFirst_zero_of_pole (hp : 0 < d.weight.natAbs)
    (hgap : 0 ≤ (d.exponent - c.exponent).re)
    (h : RealCharacterFactorPole (chB d) c) (f : KF 3 (lDC c d)) :
    inducedFirst c d 0 f = 0 := by
  let a := c.parity.val
  let b := (d.weight.natAbs + 1 + c.parity.val) % 2
  let ν := (chB d).exponent - c.exponent
  have hν : 0 ≤ (ν + (d.weight.natAbs : ℂ) / 2).re := by
    rw [show ν + (d.weight.natAbs : ℂ) / 2 = d.exponent - c.exponent by
      simp only [ν, chB_exponent]
      ring]
    exact hgap
  have h' : gammaReal.IsPole (ν + (a : ℂ)) := by
    simpa only [RealCharacterFactorPole, parity_B, Int.cast_natCast, ν, a] using h
  obtain ⟨L, hL, hfin⟩ := second_finite_of_pole hp (Nat.mod_lt _ (by decide))
    (show (a + b + d.weight.natAbs) % 2 = 1 by dsimp [a, b]; omega) hν h'
  have heq : ν + (d.weight.natAbs : ℂ) = (chA d).exponent - c.exponent + 0 := by
    simp only [ν, chA_exponent, chB_exponent]
    ring
  have hfin' : FiniteModes L (symbol (chA d) c 0) := by
    simpa only [symbol, heq, parity_A, b] using hfin
  let U : KF 3 (lCD c d) := ⟨_, inducedFirst_mem c d 0 f⟩
  have hz : U = 0 := by
    apply eq_zero_of_induced_finite (n := 3) (ds := lCD c d) rfl 0 (by decide)
      (r := 1) (s := 0) (Or.inr ⟨rfl, rfl⟩) (d := d) rfl hL U
    intro g hg j hj
    change blockFourierCoefficient 3 0 j
      (blockFrobMap (inducedFirst_dataA c d 0) (blockFrobMap (inducedFirst_dataB c d 0) f)).val g = 0
    rw [blockFourierCoefficient_blockFrobMap (inducedFirst_dataA c d 0) _ hg j, hfin' j hj, zero_mul]
  exact Subtype.ext (congrArg (fun w : KF 3 (lCD c d) => w.val) hz)

/-- For a positive absolute induction weight and a nonnegative real block exponent
difference, a pole in the first unshifted character factor forces the character-first
composite to vanish at zero shift. -/
theorem characterFirst_zero_of_pole (hp : 0 < d.weight.natAbs)
    (hgap : 0 ≤ (c.exponent - d.exponent).re)
    (h : RealCharacterFactorPole c (chA d)) (f : KF 3 (lCD c d)) :
    characterFirst c d 0 f = 0 := by
  let a := (d.weight.natAbs + 1 + c.parity.val) % 2
  let b := c.parity.val
  let ν := c.exponent - (chA d).exponent
  have hν : 0 ≤ (ν + (d.weight.natAbs : ℂ) / 2).re := by
    rw [show ν + (d.weight.natAbs : ℂ) / 2 = c.exponent - d.exponent by
      simp only [ν, chA_exponent]
      ring]
    exact hgap
  have h' : gammaReal.IsPole (ν + (a : ℂ)) := by
    simpa only [RealCharacterFactorPole, pairParity_comm (chA d) c, parity_A, Int.cast_natCast, ν, a] using h
  obtain ⟨L, hL, hfin⟩ := second_finite_of_pole hp c.parity.isLt
    (show (a + b + d.weight.natAbs) % 2 = 1 by dsimp [a, b]; omega) hν h'
  have heq : ν + (d.weight.natAbs : ℂ) = c.exponent - (chB d).exponent + 0 := by
    simp only [ν, chA_exponent, chB_exponent]
    ring
  have hfin' : FiniteModes L (symbol c (chB d) 0) := by
    simpa only [symbol, heq, pairParity_comm (chB d) c, parity_B, b] using hfin
  let U : KF 3 (lDC c d) := ⟨_, characterFirst_mem c d 0 f⟩
  have hz : U = 0 := by
    apply eq_zero_of_induced_finite (n := 3) (ds := lDC c d) rfl 0 (by decide)
      (r := 0) (s := 1) (Or.inl ⟨rfl, rfl⟩) (d := d) rfl hL U
    intro g hg j hj
    change blockFourierCoefficient 3 1 j
      (blockFrobMap (characterFirst_dataB c d 0) (blockFrobMap (characterFirst_dataA c d 0) f)).val g = 0
    rw [blockFourierCoefficient_blockFrobMap (characterFirst_dataB c d 0) _ hg j, hfin' j hj, zero_mul]
  exact Subtype.ext (congrArg (fun w : KF 3 (lDC c d) => w.val) hz)

end RealMixedPairGammaMap
end Langlands.NormalizedIntertwining.Archimedean
