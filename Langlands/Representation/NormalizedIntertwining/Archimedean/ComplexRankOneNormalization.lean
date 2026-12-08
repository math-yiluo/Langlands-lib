import Langlands.Group.GL.InversionRoots
import Langlands.LocalFactor.Archimedean.GammaSimplePoles
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneRowContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-! # The normalized complex swap scalar on compact row vectors -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor
  Langlands.LocalFactor.Archimedean BlockShape
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal (complexSelfDualMeasure)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "τ" => (Equiv.swap (0 : Fin 2) (1 : Fin 2))
local notation "U₂" => Matrix.unitaryGroup (Fin 2) ℂ

private def pairEpsilon (a : ℂˣ) (d : ComplexCharacterData) (z : ℂ) : ℂ :=
  d.epsilon a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z

/-- The scalar by which the normalized adjacent swap sends a compact row vector
to the opposite compact row vector. -/
def complexRankOneNormalizedRowScalar (a : ℂˣ) (d : Fin 2 → ComplexCharacterData)
    (s : Fin 2 → ℂ) (m : ℕ) (r : Fin 2) : ℂ :=
  (‖(a : ℂ)‖ : ℂ) * pairEpsilon a ((d 0).mul (d 1).inverse) (s 0 - s 1) *
    complexRankOneRowSign m r

theorem complexRankOneDifference_swap (d : Fin 2 → ComplexCharacterData) (s : Fin 2 → ℂ) :
    complexRankOneDifference (d ∘ τ) (permutedParameter (B := singletons 2) τ s) =
      -complexRankOneDifference d s := by
  change s (τ 0) - s (τ 1) + (d (τ 0)).exponent - (d (τ 1)).exponent = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, complexRankOneDifference]
  ring

/-- The absolute difference of the two weights is the degree of the selected row. -/
theorem complexRankOneWeight_natAbs {d : Fin 2 → ComplexCharacterData} {w : ℤ} {m : ℕ} {r : Fin 2}
    (hw : ∀ i, (d i).weight = w + if i = r then (m : ℤ) else 0) :
    ((d 0).mul (d 1).inverse).weight.natAbs = m := by
  change ((d 0).weight - (d 1).weight).natAbs = m
  rw [hw 0, hw 1]
  fin_cases r
  · change ((w + (m : ℤ)) - (w + 0)).natAbs = m
    rw [show (w + (m : ℤ)) - (w + 0) = (m : ℤ) by ring, Int.natAbs_natCast]
  · change ((w + 0) - (w + (m : ℤ))).natAbs = m
    rw [show (w + 0) - (w + (m : ℤ)) = -(m : ℤ) by ring, Int.natAbs_neg, Int.natAbs_natCast]

private theorem normalizingFactors_rankOne (a : ℂˣ) (d : Fin 2 → ComplexCharacterData)
    (s : Fin 2 → ℂ) (m : ℕ) (hm : ((d 0).mul (d 1).inverse).weight.natAbs = m) :
    let L := complexRankOneDifference d s + (m : ℂ) / 2
    normalizingNumerator complexParameterSystem τ (fun i => [d i]) s =
        gammaComplex.denominator (L + 1) ∧
      normalizingDenominator complexParameterSystem τ (fun i => [d i]) a s =
        gammaComplex.denominator L * pairEpsilon a ((d 0).mul (d 1).inverse) (s 0 - s 1) := by
  have hinv := permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  have hL : complexPairLFactor [d 0] [(d 1).inverse] = ((d 0).mul (d 1).inverse).lFactor := by
    simp [complexPairLFactor, complexPairBlocks]
  have hε (z : ℂ) :
      (complexPairEpsilon [d 0] [(d 1).inverse] a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z : ℂ) =
        pairEpsilon a ((d 0).mul (d 1).inverse) z := by
    simp [complexPairEpsilon, complexPairBlocks, pairEpsilon]
  have hγ (z : ℂ) : ((d 0).mul (d 1).inverse).lFactor.denominator z =
      gammaComplex.denominator (z + ((d 0).exponent - (d 1).exponent) + (m : ℂ) / 2) := by
    change gammaComplex.denominator (z + ((d 0).exponent + -(d 1).exponent +
      (((d 0).mul (d 1).inverse).weight.natAbs : ℂ) / 2)) = _
    rw [hm]
    congr 1
    ring
  dsimp only
  constructor
  · rw [normalizingNumerator, hinv, Finset.prod_singleton]
    change (complexPairLFactor [d 0] [(d 1).inverse]).denominator (1 + s 0 - s 1) = _
    rw [hL, hγ, complexRankOneDifference]
    congr 1
    ring
  · rw [normalizingDenominator, hinv, Finset.prod_singleton]
    change (complexPairLFactor [d 0] [(d 1).inverse]).denominator (s 0 - s 1) *
      (complexPairEpsilon [d 0] [(d 1).inverse] a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero)
        (s 0 - s 1) : ℂ) = _
    rw [hL, hγ, hε, complexRankOneDifference]
    congr 2
    ring

private theorem normalizingNumerator_rankOne_ne_zero (a : ℂˣ) (d : Fin 2 → ComplexCharacterData)
    (s : Fin 2 → ℂ) (m : ℕ) (hm : ((d 0).mul (d 1).inverse).weight.natAbs = m)
    (hs : (complexRankOneDifference d s).im ≠ 0) :
    normalizingNumerator complexParameterSystem τ (fun i => [d i]) s ≠ 0 := by
  rw [(normalizingFactors_rankOne a d s m hm).1]
  intro hz
  obtain ⟨n, hn⟩ := (gammaComplex_isPole _).mp hz
  apply hs
  simpa only [Complex.add_im, Complex.div_ofNat_im, Complex.natCast_im, Complex.neg_im,
    Complex.one_im, zero_div, add_zero, neg_zero] using congrArg Complex.im hn

set_option maxHeartbeats 1600000 in
/-- For a normalized rank-one presentation with regular unnormalized witness and
nonreal effective difference, the compact evaluation is the signed opposite row
times the denominator and the normalized scalar. -/
def ComplexRankOneNormalizationStatement : Prop :=
  ∀ (a : ℂˣ) (π : Blocks ℂ (singletons 2)) (d : Fin 2 → ComplexCharacterData),
    (∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1) →
    ∀ (P U : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ)),
      IsUnnormalizedPresentation (complexSelfDualMeasure a) τ π U →
      (∀ (t : Fin 2 → ℂ) (f : inducedKFinite π t) (k : U₂),
        (normalizingNumerator complexParameterSystem τ (fun i => [d i]) t * U.den t) *
            ((P.num t).val f).val (Unitary.toUnits k) =
          (P.den t * normalizingDenominator complexParameterSystem τ (fun i => [d i]) a t) *
            ((U.num t).val f).val (Unitary.toUnits k)) →
      ∀ (w : ℤ) (m : ℕ) (r : Fin 2),
        (∀ i, (d i).weight = w + if i = r then (m : ℤ) else 0) →
        ∀ (s : Fin 2 → ℂ), U.IsRegularAt s → (complexRankOneDifference d s).im ≠ 0 →
          ∀ (f : inducedKFinite π s),
            (∀ k : U₂, f.val (Unitary.toUnits k) = complexRankOneRowPower w m r k) →
            ∀ k : U₂, ((P.num s).val f).val (Unitary.toUnits k) =
              P.den s * complexRankOneNormalizedRowScalar a d s m r *
                complexRankOneRowPower w m (τ r) k

set_option maxHeartbeats 1600000 in
theorem complexRankOneNormalization : ComplexRankOneNormalizationStatement := by
  intro a π d hχ P U hU hP w m r hw s hUs hs f hf k
  let R : ℂ := (‖(a : ℂ)‖ : ℂ)
  let L := complexRankOneDifference d s + (m : ℂ) / 2
  let A := normalizingNumerator complexParameterSystem τ (fun i => [d i]) s
  let B := normalizingDenominator complexParameterSystem τ (fun i => [d i]) a s
  let ε := pairEpsilon a ((d 0).mul (d 1).inverse) (s 0 - s 1)
  let v := complexRankOneRowSign m r * complexRankOneRowPower w m (τ r) k
  let p := ((P.num s).val f).val (Unitary.toUnits k)
  let q := ((U.num s).val f).val (Unitary.toUnits k)
  have hm := complexRankOneWeight_natAbs hw
  have hG := normalizingFactors_rankOne a d s m hm
  have hA : A ≠ 0 := normalizingNumerator_rankOne_ne_zero a d s m hm hs
  have hB : B = L * A / (2 * (Real.pi : ℂ)) * ε := by
    rw [show B = gammaComplex.denominator L * ε from hG.2,
      gammaComplex_denominator_recurrence, show gammaComplex.denominator (L + 1) = A from hG.1.symm]
  have hPQ : (A * U.den s) * p = (P.den s * B) * q := hP s f k
  have hmeasure : (complexSelfDualMeasure a).measure = (‖(a : ℂ)‖₊ * 2) • volume :=
    complexScaledMeasure_measure _ _
  have hq := complexRankOneRowContinuation π d (complexSelfDualMeasure a) _ hmeasure
    hχ U hU w m r s f hf k
  have hcleared : L * q = U.den s * (R * 2 * (Real.pi : ℂ) * v) := by
    change L * q = _ at hq
    simpa only [NNReal.coe_mul, coe_nnnorm, Complex.ofReal_mul, NNReal.coe_ofNat, Complex.ofReal_ofNat,
      R, v, mul_assoc] using hq
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change p = P.den s * (R * ε * complexRankOneRowSign m r) * complexRankOneRowPower w m (τ r) k
  apply mul_left_cancel₀ (mul_ne_zero hA hUs)
  calc
    (A * U.den s) * p = (P.den s * B) * q := hPQ
    _ = (P.den s * A * ε / (2 * (Real.pi : ℂ))) * (L * q) := by rw [hB]; ring
    _ = _ := by
      rw [hcleared]
      dsimp only [v]
      field_simp

/-- The normalizing scalars for the two directions of the complex row swap
multiply to one. The two epsilon factors cancel the signed row factor. -/
theorem complexRankOneNormalizedRowScalar_swap (a : ℂˣ) (d : Fin 2 → ComplexCharacterData)
    (s : Fin 2 → ℂ) (w : ℤ) (m : ℕ) (r : Fin 2)
    (hw : ∀ i, (d i).weight = w + if i = r then (m : ℤ) else 0) :
    complexRankOneNormalizedRowScalar a d s m r *
      complexRankOneNormalizedRowScalar a (d ∘ τ)
        (permutedParameter (B := singletons 2) τ s) m (τ r) = 1 := by
  let R : ℂ := (‖(a : ℂ)‖ : ℂ)
  let z := s 0 - s 1
  let X := (d 0).mul (d 1).inverse
  let Y := (d 1).mul (d 0).inverse
  have hmX : X.weight.natAbs = m := complexRankOneWeight_natAbs hw
  have hmY : Y.weight.natAbs = m := by
    change ((d 1).weight - (d 0).weight).natAbs = m
    rw [show (d 1).weight - (d 0).weight = -((d 0).weight - (d 1).weight) by ring,
      Int.natAbs_neg]
    exact hmX
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)
  have hroot :
      R * R * R ^ (2 * (z - 1)) * (R * R * R ^ (2 * (-z - 1))) = 1 := by
    calc
      _ = (R ^ (2 : ℂ) * R ^ (2 * (z - 1))) * (R ^ (2 : ℂ) * R ^ (2 * (-z - 1))) := by
        rw [Complex.cpow_two]
        ring
      _ = R ^ ((2 + 2 * (z - 1)) + (2 + 2 * (-z - 1))) := by
        rw [← Complex.cpow_add _ _ hR, ← Complex.cpow_add _ _ hR, ← Complex.cpow_add _ _ hR]
      _ = 1 := by rw [show (2 + 2 * (z - 1)) + (2 + 2 * (-z - 1)) = 0 by ring, Complex.cpow_zero]
  have hchars : (X.character a : ℂ) * (Y.character a : ℂ) = 1 := by
    have h (x y : ℂˣ) : (x * y⁻¹) * (y * x⁻¹) = 1 := by group
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (h ((d 0).character a) ((d 1).character a))
  have hrow : complexRankOneRowSign m r * complexRankOneRowSign m (τ r) = (-1 : ℂ) ^ m := by
    fin_cases r
    · change complexRankOneRowSign m 0 * complexRankOneRowSign m (τ 0) = _
      simp [complexRankOneRowSign, Equiv.swap_apply_left]
    · change complexRankOneRowSign m 1 * complexRankOneRowSign m (τ 1) = _
      simp [complexRankOneRowSign, Equiv.swap_apply_right]
  have hI : Complex.I ^ m * Complex.I ^ m *
      (complexRankOneRowSign m r * complexRankOneRowSign m (τ r)) = 1 := by
    rw [hrow, ← mul_pow, Complex.I_mul_I, ← mul_pow]
    simp
  have hswap : s (τ 0) - s (τ 1) = -z := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    dsimp only [z]
    ring
  change R * pairEpsilon a X z * complexRankOneRowSign m r *
    (R * pairEpsilon a ((d (τ 0)).mul (d (τ 1)).inverse) (s (τ 0) - s (τ 1)) *
      complexRankOneRowSign m (τ r)) = 1
  rw [hswap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  change R * pairEpsilon a X z * complexRankOneRowSign m r *
    (R * pairEpsilon a Y (-z) * complexRankOneRowSign m (τ r)) = 1
  simp only [pairEpsilon, ComplexCharacterData.coe_epsilon, hmX, hmY]
  change R * (R * (X.character a : ℂ) * R ^ (2 * (z - 1)) * Complex.I ^ m) *
    complexRankOneRowSign m r * (R * (R * (Y.character a : ℂ) *
      R ^ (2 * (-z - 1)) * Complex.I ^ m) * complexRankOneRowSign m (τ r)) = 1
  calc
    _ = (R * R * R ^ (2 * (z - 1)) * (R * R * R ^ (2 * (-z - 1)))) *
        ((X.character a : ℂ) * (Y.character a : ℂ)) *
        (Complex.I ^ m * Complex.I ^ m *
          (complexRankOneRowSign m r * complexRankOneRowSign m (τ r))) := by ring
    _ = 1 := by rw [hroot, hchars, hI, one_mul, one_mul]

end Langlands.NormalizedIntertwining.Archimedean
