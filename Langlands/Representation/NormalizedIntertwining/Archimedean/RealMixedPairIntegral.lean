import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairEntireNumerator
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairReducedIntegral

/-! The two-crossing formula for the convergent mixed-size real integral. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open RealCharacterInducedSwap RealCharacterPair RealCharacterPairReducible
open RealBlockMultiplier RealBlockFrobeniusMap RealBlockMultiplierAnalytic
open RealInducedSwapRegularization (blockFrobMap_eq_smul_of_eq_on_parity)
open RealExponentDeformation (blockFrobMap_eqOn ext_of_eqOn)
open RealInducedSwapGeneric (pairParity_comm)
open BlockShape

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- The convergent singleton integral in terms of the Gamma-regularized Frobenius map,
with the unshifted reciprocal Gamma factor in the denominator. -/
theorem realSingletonCellIntegral_gammaRegularized {n : ℕ} (μ : AdditiveHaarMeasure ℝ)
    (cs : Fin n → RealCharacterData) {i j : Fin n} (hij : j.val = i.val + 1)
    (hu : 0 < ((cs i).exponent - (cs j).exponent).re)
    (hg : IsGenericParameter ((cs i).exponent - (cs j).exponent) (pairParity (cs j) (cs i)))
    (h : IsBlockFrobData n ((List.ofFn cs).map RealBlock.character)
      ((List.ofFn fun k => cs (Equiv.swap i j k)).map RealBlock.character) i.val
      (pairParity (cs j) (cs i)) (sigma0 (cs j) (cs i))
      (realGammaRegularizedMultiplier ((cs i).exponent - (cs j).exponent + 0) (pairParity (cs j) (cs i))))
    (f : KF n ((List.ofFn cs).map RealBlock.character)) :
    realSingletonCellIntegral μ (Equiv.swap i j) f.val =
      (realCharacterSwapPhase μ (pairParity (cs j) (cs i)) /
        gammaReal.denominator (realCharacterGammaArgument (cs i) (cs j))) • (blockFrobMap h f).val := by
  let ν := (cs i).exponent - (cs j).exponent
  let ε := pairParity (cs j) (cs i)
  let A := gammaReal.denominator (realCharacterGammaArgument (cs i) (cs j) + 1)
  have hε := pairParity_eq (cs j) (cs i)
  have h' : IsBlockFrobData n ((List.ofFn cs).map RealBlock.character)
      ((List.ofFn fun k => cs (Equiv.swap i j k)).map RealBlock.character) i.val ε
      (sigma0 (cs j) (cs i)) (genericMultiplier ν ε) :=
    { h with
      sym := isSymmetric_genericMultiplier ν hε
      induced_p := fun d hd => by
        have hs : RealStrictCharacterLanglandsQuotient.IsCharacterList
            ((List.ofFn fun k => cs (Equiv.swap i j k)).map RealBlock.character) := by
          intro x hx
          obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
          exact ⟨d, rfl⟩
        rw [RealStrictCharacterLanglandsQuotient.realInducedBlockAt_eq_none hs i.val] at hd
        contradiction }
  have hmul := blockFrobMap_eq_smul_of_eq_on_parity h h' (a := A)
    (fun _ hj => by
      simpa only [add_zero, A, ν, ε, realCharacterGammaArgument] using
        realGammaRegularizedMultiplier_eq_of_generic hg hj)
  rw [realSingletonCellIntegral_adjacent μ cs hij hu hε h' f, realCharacterSwapScalar_eq_ratio, hmul]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, smul_smul]
  congr 1
  dsimp [A, ε]
  ring

namespace RealMixedPair

/-- The two-block shape, with the size-two block first when `b` is true. -/
def shape (b : Bool) : BlockShape 3 where
  length := 2
  size := fun i => if b then ![2, 1] i else ![1, 2] i
  positive := by cases b <;> decide
  sum_eq := by cases b <;> decide

/-- The exchange of the two inducing blocks. -/
def blockSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def fineInducedFirst : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def fineCharacterFirst : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

private theorem fine_eq (b : Bool) : singletonPermutation (shape b) blockSwap =
    if b then fineInducedFirst else fineCharacterFirst := by
  cases b <;> apply Equiv.ext <;> intro i <;> fin_cases i <;> decide

/-- The product of the two rank-one phase factors including the Haar scaling. -/
def haarPhase (μ : AdditiveHaarMeasure ℝ) (c : RealCharacterData) (d : ComplexCharacterData) : ℂ :=
  realCharacterSwapPhase μ (pairParity c (chA d)) * realCharacterSwapPhase μ (pairParity c (chB d))

private theorem le_lQ (c : RealCharacterData) (d : ComplexCharacterData) :
    KF 3 (lDC c d) ≤ KF 3 (lQ c d) := by
  intro f hf
  refine ⟨?_, hf.2⟩
  refine ⟨by rw [posChar_lQ]; exact hf.1.1, fun p e he => ?_⟩
  rcases p with _ | _ | _ | p <;> simp [realInducedBlockAt] at he

private theorem le_lP (c : RealCharacterData) (d : ComplexCharacterData) :
    KF 3 (lCD c d) ≤ KF 3 (lP c d) := by
  intro f hf
  refine ⟨?_, hf.2⟩
  refine ⟨by rw [posChar_lP]; exact hf.1.1, fun p e he => ?_⟩
  rcases p with _ | _ | _ | p <;> simp [realInducedBlockAt] at he

private theorem generic_of_nonreal {ν : ℂ} (h : ν.im ≠ 0) (ε : ℤ) : IsGenericParameter ν ε := by
  constructor <;> intro j hj <;> apply h <;> rw [hj] <;> simp

private theorem fine_inducedFirst (μ : AdditiveHaarMeasure ℝ) (c : RealCharacterData)
    (d : ComplexCharacterData) (hpos : 0 < ((chB d).exponent - c.exponent).re)
    (him : (d.exponent - c.exponent).im ≠ 0) (f : KF 3 (lDC c d)) :
    realSingletonCellIntegral μ fineInducedFirst f.val =
      (haarPhase μ c d / reciprocalGamma true c d 0) • (entireMap true c d 0 f).val := by
  let cs : Fin 3 → RealCharacterData := ![chA d, chB d, c]
  let cs' : Fin 3 → RealCharacterData := ![chA d, c, chB d]
  have hp : 0 < ((chA d).exponent - c.exponent).re := by
    simp only [chA_exponent, chB_exponent, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.natCast_re] at hpos ⊢
    linarith [Nat.cast_nonneg (α := ℝ) d.weight.natAbs]
  let f₀ := Submodule.inclusion (le_lQ c d) f
  have hinv : permutationInversions 3 fineInducedFirst = {((0 : Fin 3), (2 : Fin 3)), (1, 2)} := by decide
  obtain ⟨A, hA⟩ := exists_realCharacterIntertwiningIntegral μ cs fineInducedFirst (by
    intro ij hij
    rw [hinv, Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl
    · exact hp
    · exact hpos)
  have hf₀ : f.val ∈ inducedKFinite (realCharacterBlocks cs) 0 := by
    rw [realCharacterBlocks_inducedKFinite_zero]
    exact f₀.2
  have hint (g : Langlands.GeneralLinear 3 ℝ) := (hA ⟨f.val, hf₀⟩ g).1
  let D₁ := RealInducedSwapShifted.swapData [.character (chA d)] [] (chB d) c
    (realGammaRegularizedCrossing (chB d) c 0) (n := 3) rfl
  let D₂ := RealInducedSwapShifted.swapData [] [.character (chB d)] (chA d) c
    (realGammaRegularizedCrossing (chA d) c 0) (n := 3) rfl
  have h₁ := realSingletonCellIntegral_gammaRegularized μ cs (i := 1) (j := 2) (by decide)
    hpos (generic_of_nonreal (by
      change ((chB d).exponent - c.exponent).im ≠ 0
      simpa [chB_exponent] using him) _) D₁ f₀
  have h₂ := realSingletonCellIntegral_gammaRegularized μ cs' (i := 0) (j := 1) (by decide)
    hp (generic_of_nonreal (by
      change ((chA d).exponent - c.exponent).im ≠ 0
      simpa [chA_exponent] using him) _) D₂ (blockFrobMap D₁ f₀)
  have hmap : blockFrobMap D₂ (blockFrobMap D₁ f₀) = entireMap true c d 0 f := by
    apply ext_of_eqOn
    exact (blockFrobMap_eqOn D₂ (RealMixedPairGammaMap.inducedFirst_dataA c d 0)
      (blockFrobMap_eqOn D₁ (RealMixedPairGammaMap.inducedFirst_dataB c d 0) (fun _ _ => rfl))).symm
  rw [fineInducedFirst, realSingletonCellIntegral_mul μ (by decide)
    (contMDiff_of_mem_realStandardModule f.2.1).continuous hint]
  change realSingletonCellIntegral μ (Equiv.swap 0 1) (realSingletonCellIntegral μ (Equiv.swap 1 2) f₀.val) = _
  change realSingletonCellIntegral μ (Equiv.swap 0 1) (blockFrobMap D₁ f₀).val =
    (realCharacterSwapPhase μ (pairParity c (chA d)) /
      gammaReal.denominator (realCharacterGammaArgument (chA d) c)) •
      (blockFrobMap D₂ (blockFrobMap D₁ f₀)).val at h₂
  rw [h₁, realSingletonCellIntegral_smul]
  let w₁ := realCharacterSwapPhase μ (pairParity c (chB d)) /
    gammaReal.denominator (realCharacterGammaArgument (chB d) c)
  let w₂ := realCharacterSwapPhase μ (pairParity c (chA d)) /
    gammaReal.denominator (realCharacterGammaArgument (chA d) c)
  have hw : w₁ * w₂ = haarPhase μ c d / reciprocalGamma true c d 0 := by
    simp [w₁, w₂, haarPhase, reciprocalGamma, firstArgument, secondArgument, div_eq_mul_inv]
    ring
  calc
    _ = w₁ • (w₂ • (blockFrobMap D₂ (blockFrobMap D₁ f₀)).val) :=
      congrArg (fun v : Langlands.GeneralLinear 3 ℝ → ℂ => w₁ • v) h₂
    _ = (w₁ * w₂) • (entireMap true c d 0 f).val :=
      (smul_smul _ _ _).trans (congrArg (fun v : KF 3 (lP c d) => (w₁ * w₂) • v.val) hmap)
    _ = _ := by rw [hw]

private theorem fine_characterFirst (μ : AdditiveHaarMeasure ℝ) (c : RealCharacterData)
    (d : ComplexCharacterData) (hpos : 0 < (c.exponent - (chA d).exponent).re)
    (him : (c.exponent - d.exponent).im ≠ 0) (f : KF 3 (lCD c d)) :
    realSingletonCellIntegral μ fineCharacterFirst f.val =
      (haarPhase μ c d / reciprocalGamma false c d 0) • (entireMap false c d 0 f).val := by
  let cs : Fin 3 → RealCharacterData := ![c, chA d, chB d]
  let cs' : Fin 3 → RealCharacterData := ![chA d, c, chB d]
  have hp : 0 < (c.exponent - (chB d).exponent).re := by
    simp only [chA_exponent, chB_exponent, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.natCast_re] at hpos ⊢
    linarith [Nat.cast_nonneg (α := ℝ) d.weight.natAbs]
  let f₀ := Submodule.inclusion (le_lP c d) f
  have hinv : permutationInversions 3 fineCharacterFirst = {((0 : Fin 3), (1 : Fin 3)), (0, 2)} := by decide
  obtain ⟨A, hA⟩ := exists_realCharacterIntertwiningIntegral μ cs fineCharacterFirst (by
    intro ij hij
    rw [hinv, Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl
    · exact hpos
    · exact hp)
  have hf₀ : f.val ∈ inducedKFinite (realCharacterBlocks cs) 0 := by
    rw [realCharacterBlocks_inducedKFinite_zero]
    exact f₀.2
  have hint (g : Langlands.GeneralLinear 3 ℝ) := (hA ⟨f.val, hf₀⟩ g).1
  let D₁ := RealInducedSwapShifted.swapData [] [.character (chB d)] c (chA d)
    (realGammaRegularizedCrossing c (chA d) 0) (n := 3) rfl
  let D₂ := RealInducedSwapShifted.swapData [.character (chA d)] [] c (chB d)
    (realGammaRegularizedCrossing c (chB d) 0) (n := 3) rfl
  have h₁ := realSingletonCellIntegral_gammaRegularized μ cs (i := 0) (j := 1) (by decide)
    hpos (generic_of_nonreal (by
      change (c.exponent - (chA d).exponent).im ≠ 0
      simpa [chA_exponent] using him) _) D₁ f₀
  have h₂ := realSingletonCellIntegral_gammaRegularized μ cs' (i := 1) (j := 2) (by decide)
    hp (generic_of_nonreal (by
      change (c.exponent - (chB d).exponent).im ≠ 0
      simpa [chB_exponent] using him) _) D₂ (blockFrobMap D₁ f₀)
  have hmap : blockFrobMap D₂ (blockFrobMap D₁ f₀) = entireMap false c d 0 f := by
    apply ext_of_eqOn
    exact (blockFrobMap_eqOn D₂ (RealMixedPairGammaMap.characterFirst_dataB c d 0)
      (blockFrobMap_eqOn D₁ (RealMixedPairGammaMap.characterFirst_dataA c d 0) (fun _ _ => rfl))).symm
  rw [fineCharacterFirst, realSingletonCellIntegral_mul μ (by decide)
    (contMDiff_of_mem_realStandardModule f.2.1).continuous hint]
  change realSingletonCellIntegral μ (Equiv.swap 1 2) (realSingletonCellIntegral μ (Equiv.swap 0 1) f₀.val) = _
  change realSingletonCellIntegral μ (Equiv.swap 1 2) (blockFrobMap D₁ f₀).val =
    (realCharacterSwapPhase μ (pairParity (chB d) c) /
      gammaReal.denominator (realCharacterGammaArgument c (chB d))) •
      (blockFrobMap D₂ (blockFrobMap D₁ f₀)).val at h₂
  rw [h₁, realSingletonCellIntegral_smul]
  let w₁ := realCharacterSwapPhase μ (pairParity (chA d) c) /
    gammaReal.denominator (realCharacterGammaArgument c (chA d))
  let w₂ := realCharacterSwapPhase μ (pairParity (chB d) c) /
    gammaReal.denominator (realCharacterGammaArgument c (chB d))
  have hw : w₁ * w₂ = haarPhase μ c d / reciprocalGamma false c d 0 := by
    simp [w₁, w₂, haarPhase, reciprocalGamma, firstArgument, secondArgument, div_eq_mul_inv,
      pairParity_comm (chA d) c, pairParity_comm (chB d) c]
    ring
  calc
    _ = w₁ • (w₂ • (blockFrobMap D₂ (blockFrobMap D₁ f₀)).val) :=
      congrArg (fun v : Langlands.GeneralLinear 3 ℝ → ℂ => w₁ • v) h₂
    _ = (w₁ * w₂) • (entireMap false c d 0 f).val :=
      (smul_smul _ _ _).trans (congrArg (fun v : KF 3 (lQ c d) => (w₁ * w₂) • v.val) hmap)
    _ = _ := by rw [hw]

set_option maxHeartbeats 650000 in
/-- The mixed-size integral in its original block coordinates agrees with the entire
crossing map times the quotient of its phase and unshifted Gamma denominator. -/
theorem integral_eq_entireMap (b : Bool) (μ : AdditiveHaarMeasure ℝ) (c : RealCharacterData)
    (d : ComplexCharacterData) (hpos : 0 < (relativeExponent b c d - (d.weight.natAbs : ℂ) / 2).re)
    (him : (relativeExponent b c d).im ≠ 0) (f : KF 3 (source b c d))
    (g : Langlands.GeneralLinear 3 ℝ) :
    (∫ x : InversionCoordinates (shape b) blockSwap → ℝ,
      f.val (inversionIntegralArgument (B := shape b) blockSwap x g) ∂(Measure.pi fun _ => μ.measure)) =
      (haarPhase μ c d / reciprocalGamma b c d 0) * (entireMap b c d 0 f).val g := by
  let φ (z : Langlands.GeneralLinear 3 ℝ) := f.val ((weylRepresentative ℝ (shape b) blockSwap)⁻¹ * z * g)
  have hcoords := integral_inversionRadical_singletonPermutation (shape b) blockSwap ℝ μ.measure φ
  have h : realSingletonCellIntegral μ (singletonPermutation (shape b) blockSwap) f.val =
      (haarPhase μ c d / reciprocalGamma b c d 0) • (entireMap b c d 0 f).val := by
    rw [fine_eq]
    cases b
    · have hp : 0 < (c.exponent - (chA d).exponent).re := by
        change 0 < (c.exponent - d.exponent - (d.weight.natAbs : ℂ) / 2).re at hpos
        simpa only [chA_exponent, sub_add_eq_sub_sub] using hpos
      exact fine_characterFirst μ c d hp him f
    · have hp : 0 < ((chB d).exponent - c.exponent).re := by
        simp only [relativeExponent, ↓reduceIte, Complex.sub_re,
          Complex.div_ofNat_re, Complex.natCast_re, chB_exponent] at hpos ⊢
        linarith
      exact fine_inducedFirst μ c d hp him f
  refine hcoords.symm.trans ?_
  unfold φ
  rw [← weylRepresentative_singletonPermutation (shape b) blockSwap ℝ]
  exact congrFun h g

end RealMixedPair
end Langlands.NormalizedIntertwining.Archimedean
