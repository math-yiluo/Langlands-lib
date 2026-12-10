import Langlands.Covering.KazhdanPatterson.KPComplexNormalizationComparison

/-! Comparison with the normalized complex singleton presentation. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor
  Langlands.LocalFactor.Archimedean Langlands.NormalizedIntertwining
  Langlands.NormalizedIntertwining.Archimedean BlockShape
open Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent (SingletonSwapPresentation)
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal (complexSelfDualMeasure)
open scoped NNReal

local notation "ΓD" => gammaComplex.denominator

/-- For adjacent complex singleton blocks the normalizing factors come from the
character of one ordered pair of blocks. -/
theorem kpComplexAdjacentMWFactors {r : ℕ} {i j : Fin r} (hij : j.val = i.val + 1)
    (d : Fin r → ComplexCharacterData) (a : ℂˣ) (s : Fin r → ℂ) :
    let χ := (d i).mul (d j).inverse
    let z := s i - s j
    let t := z + χ.exponent + (χ.weight.natAbs : ℂ) / 2
    normalizingNumerator complexParameterSystem (Equiv.swap i j) (fun u => [d u]) s =
        ΓD (1 + t) ∧
      normalizingDenominator complexParameterSystem (Equiv.swap i j) (fun u => [d u]) a s =
        (χ.epsilon a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z : ℂ) * ΓD t := by
  let χ := (d i).mul (d j).inverse
  have hL : complexPairLFactor [d i] [(d j).inverse] = χ.lFactor := by
    simp [χ, complexPairLFactor, complexPairBlocks]
  have hε (z : ℂ) :
      complexPairEpsilon [d i] [(d j).inverse] a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z =
        χ.epsilon a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z := by
    simp [χ, complexPairEpsilon, complexPairBlocks]
  have hγ (z : ℂ) : χ.lFactor.denominator z =
      ΓD (z + (χ.exponent + (χ.weight.natAbs : ℂ) / 2)) := rfl
  have hInv := permutationInversions_adjacentSwap hij.symm
  dsimp only
  constructor
  · rw [normalizingNumerator, hInv, Finset.prod_singleton]
    change (complexPairLFactor [d i] [(d j).inverse]).denominator (1 + s i - s j) = _
    rw [hL, hγ]
    congr 1
    ring
  · rw [normalizingDenominator, hInv, Finset.prod_singleton]
    change (complexPairLFactor [d i] [(d j).inverse]).denominator (s i - s j) *
      (complexPairEpsilon [d i] [(d j).inverse] a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) (s i - s j) : ℂ) = _
    rw [hL, hγ, hε]
    change ΓD (s i - s j + (χ.exponent + (χ.weight.natAbs : ℂ) / 2)) *
      (χ.epsilon a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) (s i - s j) : ℂ) =
        (χ.epsilon a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) (s i - s j) : ℂ) *
          ΓD (s i - s j + χ.exponent + (χ.weight.natAbs : ℂ) / 2)
    rw [add_assoc, mul_comm]

set_option backward.isDefEq.respectTransparency false in
private theorem kpComplexAdjacent_num_apply_eq_den_mul_value {m : ℕ} {i j : Fin (m + 1)}
    {π : Blocks ℂ (singletons (m + 1))} (P : SingletonSwapPresentation i j π)
    (s : Fin (m + 1) → ℂ) (hs : P.IsRegularAt s)
    (f : inducedKFinite (B := singletons (m + 1)) π s) (g : GeneralLinear (m + 1) ℂ) :
    ((P.num s).val f).val g = P.den s * ((P.value s).val f).val g := by
  have h : P.den s • P.value s = P.num s := smul_inv_smul₀ hs _
  exact (congrArg (fun A : _ => (A.val f).val g) h).symm

set_option maxHeartbeats 1300000 in
/-- On a right half-plane of convergence of the standard integral, the value
of a regular normalized presentation is related to the complex coordinate
integral by the two reciprocal Gamma factors, the Tate epsilon, the Haar
scale, and the sign of the first exchanged block. -/
def KPComplexAdjacentMWComparisonStatement : Prop :=
  ∀ (m : ℕ) {i j : Fin (m + 1)}, j.val = i.val + 1 →
    ∀ (a : ℂˣ) (π : Blocks ℂ (singletons (m + 1))),
      (∀ u, (π u).IsIrreducibleAdmissible) →
      ∀ (d : Fin (m + 1) → ComplexCharacterData),
        IsBlockParameters complexParameterSystem π (fun u => [d u]) →
        ∀ (P : SingletonSwapPresentation i j π),
          IsNormalizedPresentation (B := singletons (m + 1))
            complexParameterSystem a (Equiv.swap i j) π P →
          ∃ c : ℝ, ∀ (s : Fin (m + 1) → ℂ), c < (s i - s j).re →
            P.IsRegularAt s → ∀ f : inducedKFinite (B := singletons (m + 1)) π s,
              f.val ∈ principalSeries ℂ (m + 1)
                (kpComplexCharacterFamily (fun u => (d u).weight) (fun u => s u + (d u).exponent)) →
              ∀ g : GeneralLinear (m + 1) ℂ,
                let χ := (d i).mul (d j).inverse
                let z := s i - s j
                let t := z + χ.exponent + (χ.weight.natAbs : ℂ) / 2
                ΓD (1 + t) * ((P.value s).val f).val g =
                  ((‖(a : ℂ)‖ : ℂ) * (-1 : ℂ) ^ (d i).weight *
                    (χ.epsilon a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z : ℂ)) *
                      (ΓD t * kpComplexIntertwiningIntegral (Equiv.swap i j) f.val g)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
theorem kpComplexAdjacentMWComparison : KPComplexAdjacentMWComparisonStatement := by
  intro m i j hij a π hπ d hd P hP
  obtain ⟨ds, U, hds, ⟨c, hc⟩, hPU⟩ := hP
  obtain ⟨hNum, hDen⟩ := complex_normalizingFactors_eq (B := singletons (m + 1))
    hπ (Equiv.swap i j) a ds (fun u => [d u]) hds hd
  rw [hNum, hDen] at hPU
  refine ⟨c, fun s hs hPs f hf g => ?_⟩
  have hinv := permutationInversions_adjacentSwap hij.symm
  obtain ⟨hUs, hU⟩ := hc s (by simpa only [BlockShape.singletons_length, hinv,
    Finset.mem_singleton, forall_eq] using hs)
  have hfg : ((U.value s).val f).val g =
      (‖(a : ℂ)‖ : ℂ) * (-1 : ℂ) ^ (d i).weight *
        kpComplexIntertwiningIntegral (Equiv.swap i j) f.val g :=
    kpComplexSimpleIntegralComparison_of_mem m hij a π (fun u => (d u).weight)
      s (fun u => s u + (d u).exponent) (U.value s) hU f hf g
  let χ := (d i).mul (d j).inverse
  let z := s i - s j
  let t := z + χ.exponent + (χ.weight.natAbs : ℂ) / 2
  let ε := (χ.epsilon a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z : ℂ)
  obtain ⟨hn, hd⟩ := kpComplexAdjacentMWFactors hij d a s
  have he : (ΓD (1 + t) * U.den s) * ((P.num s).val f).val g =
      (P.den s * (ε * ΓD t)) * ((U.num s).val f).val g := by
    have h := hPU s
    rw [hn, hd] at h
    exact congrArg (fun A : _ => (A.val f).val g) h
  rw [kpComplexAdjacent_num_apply_eq_den_mul_value P s hPs f g,
    kpComplexAdjacent_num_apply_eq_den_mul_value U s hUs f g] at he
  have hreg : U.den s * P.den s ≠ 0 := mul_ne_zero hUs hPs
  have hvalue : ΓD (1 + t) * ((P.value s).val f).val g =
      (ε * ΓD t) * ((U.value s).val f).val g := by
    apply mul_left_cancel₀ hreg
    linear_combination he
  change ΓD (1 + t) * ((P.value s).val f).val g =
    ((‖(a : ℂ)‖ : ℂ) * (-1 : ℂ) ^ (d i).weight * ε) *
      (ΓD t * kpComplexIntertwiningIntegral (Equiv.swap i j) f.val g)
  rw [hvalue, hfg]
  ring

/-- Converting a cleared complex singleton comparison into the successive
Gamma normalization and the symmetric Gamma normalization on their regular
loci. The second argument is the Gamma argument of the reversed pair. -/
theorem kpComplexAdjacentMWScalarConversion (n : ℕ)
    {t t' scale J M : ℂ} (hscale : scale ≠ 0)
    (ht : ΓD (1 + t) ≠ 0) (hn : ΓD (1 + (n : ℂ) * t) ≠ 0)
    (hnt : ΓD ((n : ℂ) * t) ≠ 0)
    (h : ΓD (1 + t) * M = scale * ΓD t * J) :
    (ΓD ((n : ℂ) * t) / ΓD (1 + (n : ℂ) * t)) * J = ((n : ℂ) / scale) * M ∧
      (ΓD (1 + (n : ℂ) * t') / ΓD (1 + (n : ℂ) * t)) * J =
        ((n : ℂ) * ΓD (1 + (n : ℂ) * t') / (scale * ΓD ((n : ℂ) * t))) * M := by
  have hΓ := kpComplexGammaRatioScale n t
  rw [add_comm t 1, add_comm ((n : ℂ) * t) 1] at hΓ
  have hJ : scale * ΓD ((n : ℂ) * t) * J = (n : ℂ) * ΓD (1 + (n : ℂ) * t) * M := by
    apply mul_left_cancel₀ ht
    linear_combination scale * J * hΓ - (n : ℂ) * ΓD (1 + (n : ℂ) * t) * h
  constructor
  · field_simp
    linear_combination hJ
  · field_simp
    linear_combination ΓD (1 + (n : ℂ) * t') * hJ

end Langlands.KazhdanPatterson
