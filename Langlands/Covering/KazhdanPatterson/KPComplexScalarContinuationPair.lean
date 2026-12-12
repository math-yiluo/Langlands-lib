import Langlands.Covering.KazhdanPatterson.KPComplexAdjacentScalarInverse
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningDomination
import Langlands.Covering.KazhdanPatterson.KPSelectedLocalContinuation

/-! # The pair of complex scalar continuations -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open MeasureTheory Set Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean BlockShape
open scoped Manifold Matrix.Norms.Operator

variable {r : ℕ}

local notation "V" => Fin r → ℂ
local notation "G" => GeneralLinear r ℂ
local notation "ΓD" => gammaComplex.denominator

/-- In the complex scalar model the selected-coordinate continuation is expressed
in the full exponents of the principal series. -/
def IsKPComplexSelectedContinuation (n : ℕ) (i j : Fin r) (k : Fin r → ℤ)
    (F H : V → G → ℂ) : Prop :=
  let w := Equiv.swap i j
  let D (z : ℂ) := ΓD (z + (n : ℂ) * ((k j - k i).natAbs : ℂ) / 2)
  IsKPSelectedLocalContinuation (kpComplexCoordinateMeasure (InversionRoot w))
    (fun s : V => (n : ℂ) * (s i - s j)) 0 D H id
    (fun s g x => F s ((permutation r ℂ w)⁻¹ *
      ((inversionCoordinates (F := ℂ) w).symm x).val * g))

private theorem mem_complexSimpleRegion {i j : Fin r} (hij : j.val = i.val + 1)
    {s : V} (hs : 0 < (s i - s j).re) : s ∈ kpComplexIntertwiningRegion (Equiv.swap i j) := by
  intro a b hab hba
  have hp : (a, b) ∈ reversedPairs (simpleReflection i j) :=
    (mem_reversedPairs_of_lt hab).2 hba
  rcases (mem_reversedPairs_simpleReflection hij.symm).mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [ha, hb] using hs
  · have hh : j.val < i.val := by simpa only [ha, hb, Fin.lt_def] using hab
    omega

private theorem IsKPComplexSimpleFlatValue.selectedComparison {n : ℕ} (hn : 0 < n)
    {i j : Fin r} (hij : j.val = i.val + 1) {k : Fin r → ℤ} {F H : V → G → ℂ}
    (hF : IsKPComplexFlatFamily k F) (hH : IsKPComplexSimpleFlatValue n i j k F H) :
    IsKPComplexSelectedContinuation n i j k F H := by
  let w := Equiv.swap i j
  have hRe (s : V) : ((n : ℂ) * (s i - s j)).re = (n : ℝ) * (s i - s j).re := by
    simp [Complex.mul_re]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro g
    simpa only [zero_add, hRe] using hH.1 g
  · intro s hs g
    change 0 < 0 + ((n : ℂ) * (s i - s j)).re at hs
    rw [zero_add, hRe, mul_pos_iff_of_pos_left hnR] at hs
    have hcts : Continuous (fun x : InversionRoot w → ℂ =>
        F s ((permutation r ℂ w)⁻¹ * ((inversionCoordinates (F := ℂ) w).symm x).val * g)) :=
      (hF.1 s).1.continuous.comp ((continuous_const.mul
        (continuous_subtype_val.comp (inversionCoordinates (F := ℂ) w).symm.continuous)).mul
          continuous_const)
    have he (z : ℂ) : (z + (n : ℂ) * (s i - s j)) + (n : ℂ) * ((k j - k i).natAbs : ℂ) / 2 =
        z + complexSimpleGammaArgument n (k j - k i) (s i - s j) := by
      unfold complexSimpleGammaArgument
      ring
    have he₀ := he 0
    rw [zero_add] at he₀
    refine ⟨hcts.measurable,
      integrable_kpComplexIntertwiningIntegrand (mem_complexSimpleRegion hij hs) (hF.1 s) g, ?_⟩
    simpa only [he, he₀, id_eq, zero_add, add_comm ((n : ℂ) * (s i - s j)) 1,
      kpComplexIntertwiningIntegral] using hH.2 s hs g

private theorem exists_simpleFlatValue {n : ℕ} (hn : 0 < n) {i j : Fin r}
    (hij : j.val = i.val + 1) {k : Fin r → ℤ} {F : V → G → ℂ}
    (hF : IsKPComplexFlatFamily k F) :
    ∃ H, IsKPComplexSimpleFlatValue n i j k F H := by
  choose H hH hval using fun g => kpComplexSimpleNormalization n hn hF hij g
  exact ⟨fun s g => H g s, hH, fun s hs g => hval g s hs⟩

/-- A compact-finite complex scalar flat family has a selected continuation. On
a common open dense locus in the two strips, the continued value supplies the
reverse flat family and the reverse continuation multiplies the input by \(n^2\). -/
def KPComplexScalarContinuationPairStatement : Prop :=
  ∀ (n m : ℕ), 0 < n → ∀ {i j : Fin (m + 1)}, j.val = i.val + 1 →
  ∀ (d : Fin (m + 1) → ComplexCharacterData),
    let k := fun u => (d u).weight
    let w := Equiv.swap i j
    let k' := k ∘ w.symm
    let ρ := permutedParameter (B := singletons (m + 1)) w
    ∃ U : Set (Fin (m + 1) → ℂ), IsOpen U ∧ Dense U ∧
      ∀ F : (Fin (m + 1) → ℂ) → GeneralLinear (m + 1) ℂ → ℂ,
        IsKPComplexFlatFamily k F →
        (∃ t, F t ∈ kFiniteFunctions (principalSeries ℂ (m + 1) (kpComplexCharacterFamily k t))
          (unitaryCompact ℂ (m + 1))) →
        ∃ H, IsKPComplexSelectedContinuation n i j k F H ∧
          ∀ s ∈ U, -1 < (n : ℝ) * (s i - s j).re → (n : ℝ) * (s i - s j).re < 1 →
            H s ∈ kFiniteFunctions (principalSeries ℂ (m + 1) (kpComplexCharacterFamily k' (ρ s)))
              (unitaryCompact ℂ (m + 1)) ∧
            ∃ H', IsKPComplexSelectedContinuation n i j k' (kpComplexFlatExtension (H s)) H' ∧
              H' (ρ s) = (n : ℂ) ^ 2 • F s

theorem kpComplexScalarContinuationPair : KPComplexScalarContinuationPairStatement := by
  intro n m hn i j hij d k w k' ρ
  obtain ⟨U, hU, hDense, hInverse⟩ := kpComplexAdjacentScalarInverse n m hn hij d
  refine ⟨U, hU, hDense, ?_⟩
  intro F hF hfin
  obtain ⟨H, hH⟩ := exists_simpleFlatValue hn hij hF
  refine ⟨H, hH.selectedComparison hn hij hF, ?_⟩
  intro s hs hlo hhi
  obtain ⟨hmem, hreverse⟩ := hInverse F H hF hfin hH s hs hlo hhi
  have hF' := isKPComplexFlatFamily_flatExtension hmem
  obtain ⟨H', hH'⟩ := exists_simpleFlatValue hn hij hF'
  exact ⟨hmem, H', hH'.selectedComparison hn hij hF', hreverse H' hH'⟩

end Langlands.KazhdanPatterson
