import Langlands.Representation.Archimedean.ComplexPermutationSwap
import Langlands.Covering.KazhdanPatterson.KPComplexExceptionalWhittakerStatement
import Langlands.LocalFactor.ComplexCharacterExistence
import Langlands.Representation.Archimedean.ComplexStrictLanglandsQuotient
import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleSplit
import Langlands.Global.RankinSelberg.ComplexJacquetUnipotentMeasure

/-!
# Character data of the exceptional principal series over `ℂ`

For continuous characters `χ 0, …, χ m` of `ℂˣ`, this module builds the list of complex character
data `exceptionalData m χ hχ` whose position characters are the `χ i`, identifies the principal
series of `χ` and of the reversed characters `i ↦ χ (m - i)` with the standard modules of this
list and of its reverse, and shows that under Kazhdan and Patterson's exceptional condition with
`m + 1 ≤ n` the exponents satisfy `Re(e_i) - Re(e_j) = (j - i)/n`. Consequently the list is in
Langlands order, its exponents decrease strictly, and no two of its characters are linked.
It also compares an arbitrary Haar measure on the upper unipotent group with the entry-product
Haar measure.
-/

noncomputable section

open MeasureTheory
open scoped NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.ComplexPartialJacquet (IsPhasePower IsStrictlyDominant)
open Langlands.Archimedean.ComplexGramFormula (complexPositionExponent)

/-! ## Character data -/

/-- Weight and exponent data of a continuous character of `ℂˣ`. -/
def characterData (η : ℂˣ →* ℂˣ) (hη : Continuous η) : ComplexCharacterData :=
  complexCharacterData ⟨η, hη⟩

@[simp] theorem characterData_character (η : ℂˣ →* ℂˣ) (hη : Continuous η) (z : ℂˣ) :
    (characterData η hη).character z = η z := rfl

/-- The list of character data of `χ 0, …, χ m`. -/
def exceptionalData (m : ℕ) (χ : ℕ → ℂˣ →* ℂˣ) (hχ : ∀ i, Continuous (χ i)) :
    List ComplexCharacterData :=
  List.ofFn fun i : Fin (m + 1) => characterData (χ i) (hχ i)

variable {m : ℕ} {χ : ℕ → ℂˣ →* ℂˣ} {hχ : ∀ i, Continuous (χ i)}

@[simp] theorem length_exceptionalData : (exceptionalData m χ hχ).length = m + 1 := by
  simp [exceptionalData]

theorem complexPositionExponent_of_lt :
    ∀ (ds : List ComplexCharacterData) (i : ℕ) (hi : i < ds.length),
      complexPositionExponent ds i = (ds[i]'hi).exponent
  | [], _, hi => absurd hi (by simp)
  | d :: _, 0, _ => rfl
  | _ :: ds, i + 1, hi => complexPositionExponent_of_lt ds i (by simpa using hi)

theorem complexPositionCharacter_exceptionalData {i : ℕ} (hi : i < m + 1) :
    complexPositionCharacter (exceptionalData m χ hχ) i = fun z => ((χ i z : ℂˣ) : ℂ) := by
  rw [Langlands.Archimedean.ComplexPermutation.complexPositionCharacter_eq_get _ i (by simpa using hi),
    List.get_eq_getElem]
  funext z
  simp only [exceptionalData, List.getElem_ofFn, characterData_character]

theorem complexPositionCharacter_exceptionalData_reverse {i : ℕ} (hi : i < m + 1) :
    complexPositionCharacter (exceptionalData m χ hχ).reverse i =
      fun z => ((χ (m - i) z : ℂˣ) : ℂ) := by
  rw [Langlands.Archimedean.ComplexPermutation.complexPositionCharacter_eq_get _ i (by simpa using hi),
    List.get_eq_getElem]
  funext z
  rw [List.getElem_reverse]
  simp only [exceptionalData, List.getElem_ofFn, characterData_character]
  congr 3
  simp only [List.length_ofFn]
  omega

/-- The exponent of `|z|²` in `χ i`. -/
def exponent (m : ℕ) (χ : ℕ → ℂˣ →* ℂˣ) (hχ : ∀ i, Continuous (χ i)) (i : ℕ) : ℂ :=
  complexPositionExponent (exceptionalData m χ hχ) i

/-! ## Principal series depend on the first `N` characters only -/

theorem principalSeriesCharacter_congr {F : Type} [RCLike F] {N : ℕ} {χ₁ χ₂ : ℕ → Fˣ → ℂ}
    (h : ∀ i < N, χ₁ i = χ₂ i) (a : Fin N → Fˣ) :
    principalSeriesCharacter F N χ₁ a = principalSeriesCharacter F N χ₂ a := by
  unfold principalSeriesCharacter
  exact Finset.prod_congr rfl fun i _ => by rw [h i i.isLt]

theorem principalSeries_congr {F : Type} [RCLike F] {N : ℕ} {χ₁ χ₂ : ℕ → Fˣ → ℂ}
    (h : ∀ i < N, χ₁ i = χ₂ i) : principalSeries F N χ₁ = principalSeries F N χ₂ := by
  ext f
  simp only [mem_principalSeries_iff, principalSeriesCharacter_congr h]

theorem principalSeries_eq_exceptionalData :
    principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) =
      complexStandardModule (m + 1) (exceptionalData m χ hχ) :=
  principalSeries_congr fun _ hi => (complexPositionCharacter_exceptionalData hi).symm

theorem principalSeries_reverse_eq_exceptionalData :
    principalSeries ℂ (m + 1) (fun i z => ((χ (m - i) z : ℂˣ) : ℂ)) =
      complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse :=
  principalSeries_congr fun _ hi => (complexPositionCharacter_exceptionalData_reverse hi).symm

/-! ## Exponents under the exceptional condition -/

theorem isPhasePower_exceptionalData :
    IsPhasePower (complexPositionCharacter (exceptionalData m χ hχ)) (exponent m χ hχ) :=
  ComplexStrictLanglandsQuotient.isPhasePower _

theorem characterData_exponent (i : Fin (m + 1)) :
    (characterData (χ i) (hχ i)).exponent = exponent m χ hχ i := by
  unfold exponent
  rw [complexPositionExponent_of_lt _ i (by rw [length_exceptionalData]; exact i.isLt)]
  simp only [exceptionalData, List.getElem_ofFn]

theorem norm_character {i : ℕ} (hi : i < m + 1) (z : ℂˣ) :
    ‖((χ i z : ℂˣ) : ℂ)‖ = ‖(z : ℂ)‖ ^ (2 * (exponent m χ hχ i).re) := by
  have h := (isPhasePower_exceptionalData (m := m) (χ := χ) (hχ := hχ)).norm i z
  rwa [complexPositionCharacter_exceptionalData hi] at h

/-- Under the exceptional condition, consecutive exponents differ in real part by `1/n`. -/
theorem exponent_re_sub_succ {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) {i : ℕ} (hi : i < m) :
    (exponent m χ hχ i).re - (exponent m χ hχ (i + 1)).re = 1 / n := by
  set two : ℂˣ := Units.mk0 2 two_ne_zero
  have hn2 : ‖((two : ℂˣ) : ℂ)‖ = 2 := by simp [two]
  have h := congrArg norm (hexc i hi two)
  have hR : ‖((‖((two : ℂˣ) : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ = 4 := by
    rw [hn2, Complex.norm_real]; norm_num
  rw [hR, norm_pow, norm_div, norm_character (m := m) (hχ := hχ) (i := i) (by omega),
    norm_character (m := m) (hχ := hχ) (i := i + 1) (by omega), hn2, ← Real.rpow_sub two_pos,
    ← Real.rpow_mul_natCast (by norm_num)] at h
  have hl := congrArg Real.log h
  rw [Real.log_rpow two_pos] at hl
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmain := mul_right_cancel₀ hlog.ne' (hl.trans h4)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [eq_div_iff hn'.ne']
  linarith

theorem exponent_re_eq {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    ∀ i ≤ m, (exponent m χ hχ i).re = (exponent m χ hχ 0).re - i / n
  | 0, _ => by simp
  | i + 1, hi => by
      have h₁ := exponent_re_eq hn hexc i (by omega)
      have h₂ := exponent_re_sub_succ (hχ := hχ) hn hexc (i := i) (by omega)
      push_cast
      rw [add_div]
      linarith

theorem exponent_re_sub {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) {i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) :
    (exponent m χ hχ i).re - (exponent m χ hχ j).re = ((j : ℝ) - i) / n := by
  rw [exponent_re_eq hn hexc i hi, exponent_re_eq hn hexc j hj]
  ring

theorem isStrictlyDominant_exponent {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    IsStrictlyDominant (exponent m χ hχ) m := by
  intro l hl
  have h := exponent_re_sub_succ (hχ := hχ) hn hexc hl
  have : (0 : ℝ) < 1 / n := by positivity
  linarith

theorem isComplexLanglandsOrdered_exceptionalData {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    IsComplexLanglandsOrdered (exceptionalData m χ hχ) := by
  unfold IsComplexLanglandsOrdered
  rw [exceptionalData, List.pairwise_ofFn]
  intro i j hij
  rw [characterData_exponent (m := m) (hχ := hχ) i, characterData_exponent (m := m) (hχ := hχ) j]
  have h := exponent_re_sub (hχ := hχ) hn hexc (i := i) (j := j)
    (by have := i.isLt; omega) (by have := j.isLt; omega)
  have hlt : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast (show (i : ℕ) < j from hij)
  have : (0 : ℝ) ≤ (((j : ℕ) : ℝ) - (i : ℕ)) / n :=
    div_nonneg (by linarith) (Nat.cast_nonneg n)
  linarith

theorem isComplexUnlinked_exceptionalData {n : ℕ} (hmn : m + 1 ≤ n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    IsComplexUnlinked (exceptionalData m χ hχ) := by
  have hn : 0 < n := by omega
  unfold IsComplexUnlinked
  rw [exceptionalData, List.pairwise_ofFn]
  intro i j hij ⟨p, q, hpq, hp, hq⟩
  have hsum : (((p + q : ℤ) : ℂ)) = 2 * ((characterData (χ i) (hχ i)).exponent -
      (characterData (χ j) (hχ j)).exponent) := by
    push_cast
    rw [← hp, ← hq]
    ring
  rw [characterData_exponent (m := m) (hχ := hχ) i, characterData_exponent (m := m) (hχ := hχ) j] at hsum
  have hre := congrArg Complex.re hsum
  simp only [Complex.intCast_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.sub_re, zero_mul, sub_zero] at hre
  have h := exponent_re_sub (hχ := hχ) hn hexc (i := i) (j := j)
    (by have := i.isLt; omega) (by have := j.isLt; omega)
  rw [h] at hre
  have hlt : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast (show (i : ℕ) < j from hij)
  have hjm : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast (show (j : ℕ) ≤ m by have := j.isLt; omega)
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : (0 : ℝ) < ((p + q : ℤ) : ℝ) := by
    rw [hre]; apply mul_pos two_pos; apply div_pos _ hn'; linarith
  have hhigh : ((p + q : ℤ) : ℝ) < 2 := by
    rw [hre, mul_comm, div_mul_eq_mul_div, div_lt_iff₀ hn']
    nlinarith
  have hlow' : 0 < p + q := by exact_mod_cast hlow
  have hhigh' : p + q < 2 := by exact_mod_cast hhigh
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpq
  rcases lt_or_gt_of_ne hp0 with hp0 | hp0
  · have : q < 0 := by
      by_contra hq0
      push Not at hq0
      nlinarith
    omega
  · have : 0 < q := by
      by_contra hq0
      push Not at hq0
      nlinarith
    omega

/-! ## Haar measures on the upper unipotent group -/

section Haar

open HarmonicAnalysis (AdditiveHaarMeasure)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar entryHaar_isHaar)

/-- Every Haar measure on the upper unipotent group of `GL_{m+1}(ℂ)`, with its Borel structure, is a
positive multiple of the entry-product Haar measure of any additive Haar measure on `ℂ`. -/
theorem exists_eq_smul_entryHaar (ν : AdditiveHaarMeasure ℂ) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    ∀ μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ), μ.IsHaarMeasure →
      ∃ c : ℝ≥0, 0 < c ∧ μ = c • entryHaar ν (m + 1) := by
  let : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
  have : BorelSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := ⟨rfl⟩
  intro μ hμ
  let e := GeneralLinear.upperEntryCoordinates (m + 1) (K := ℂ)
  have : (entryHaar ν (m + 1)).IsHaarMeasure := entryHaar_isHaar ν (m + 1)
  have : LocallyCompactSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) :=
    e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology (GeneralLinear.upperUnipotent (m + 1) ℂ) :=
    e.secondCountableTopology
  exact ⟨Measure.haarScalarFactor μ (entryHaar ν (m + 1)),
    Measure.haarScalarFactor_pos_of_isHaarMeasure _ _,
    Measure.isMulLeftInvariant_eq_smul μ (entryHaar ν (m + 1))⟩

end Haar

end Langlands.KazhdanPatterson.ComplexExceptional
