import Langlands.BaseChange.RegularCoefficientSlice
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.BaseChange.SigmaLiftCharacterIdentity.LocalValues
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.JacquetLanglands.DivisionRegularTransferStatement
import Langlands.JacquetLanglands.DivisionMatchingIntegralStatement
import Langlands.JacquetLanglands.TransferInputs.DivisionCoefficientCutoff

/-! # Matching tests for local character values -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange (IsEllipticSupported exists_conj_of_regular_coefficients_eq)
open Langlands.BaseChange.SigmaLiftCharacterIdentity (coefficients continuous_coefficients
  conjugacySaturation conj_mem_conjugacySaturation evaluate_saturation)
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.HarmonicAnalysis.Distribution (multiplyTest)
open MeasureTheory

universe u uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D] {n : ℕ}

private theorem exists_coefficient_neighbourhood {g : GeneralLinear n F}
    (hg : IsRegularElliptic g) {U : Set (GeneralLinear n F)} (hU : IsOpen U) (hgU : g ∈ U) :
    ∃ C : Set (Fin n → F), IsClopen C ∧ coefficients g ∈ C ∧
      ∀ b ∈ C, ∃ y ∈ U, IsRegularElliptic y ∧ coefficients y = b := by
  let := LocalGalois.localNormedField F
  have := LocalGalois.localNormedField_complete F
  have := BruhatTits.localField_t2Space F
  have := BruhatTits.localField_totallyDisconnectedSpace F
  obtain ⟨V, hgV, t, hV, ht, ht₀, _, htcoeff⟩ :=
    BaseChange.regularCoefficientSlice F n 1 g Nat.zero_lt_one hg.1
  let s : V → GeneralLinear n F := fun b => g * t b
  let W : Set V := s ⁻¹' (U ∩ {y | IsRegularElliptic y})
  have hW : IsOpen W := (hU.inter (BaseChange.isOpen_regularElliptic F n)).preimage
    (continuous_const.mul ht)
  have hs₀ : s ⟨coefficients g, hgV⟩ = g := by simp only [s, ht₀, mul_one]
  have hmem : coefficients g ∈ Subtype.val '' W :=
    ⟨⟨coefficients g, hgV⟩, by
      change s ⟨coefficients g, hgV⟩ ∈ U ∩ {y | IsRegularElliptic y}
      rw [hs₀]
      exact ⟨hgU, hg⟩, rfl⟩
  obtain ⟨C, hC, hgC, hCV⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1
    ((hV.isOpenMap_subtype_val W hW).mem_nhds hmem)
  refine ⟨C, hC, hgC, fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hCV hb
  exact ⟨s a, ha.1, ha.2, by simpa only [s, pow_one] using htcoeff a⟩

private theorem exists_test_of_integral_one {X : Type u} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ f : SchwartzBruhat X, Function.support f ⊆ U ∧ (∫ y, f y ∂μ) = 1 := by
  obtain ⟨K, hKc, hKo, hxK, hKU⟩ := exists_isCompact_isClopen_subset hU hx
  let f := Hecke.TestFunction.characteristic hKo hKc
  have hsupp : Function.support (f : X → ℂ) = K :=
    Hecke.TestFunction.support_characteristic hKo hKc
  have hint : ∫ y, f y ∂μ = ((μ K).toReal : ℂ) := by
    change ∫ y, K.indicator (fun _ => (1 : ℂ)) y ∂μ = _
    rw [integral_indicator_const _ hKo.isClosed.measurableSet, Measure.real]
    simp
  have hne : ((μ K).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos
      (hKo.isOpen.measure_pos μ ⟨x, hxK⟩).ne' hKc.measure_lt_top.ne).ne'
  refine ⟨((μ K).toReal : ℂ)⁻¹ • f, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ Function.support (f : X → ℂ) := right_ne_zero_of_mul hy
    exact hKU (hsupp ▸ hy')
  · change (∫ y, ((μ K).toReal : ℂ)⁻¹ * f y ∂μ) = 1
    rw [integral_const_mul, hint, inv_mul_cancel₀ hne]

/-- Matching tests of mass one can be supported in a prescribed division neighbourhood
and in the conjugacy saturation of a prescribed split neighbourhood. -/
theorem exists_normalized_matching_tests
    (htransfer : DivisionRegularTransferStatement.{u})
    (hintegral : DivisionMatchingIntegralStatement.{u})
    (hn : Module.finrank F D = n ^ 2)
    {g : GeneralLinear n F} {g' : Dˣ} (hgg' : Corresponds F D g g')
    {U : Set (GeneralLinear n F)} {U' : Set Dˣ}
    (hU : IsOpen U) (hU' : IsOpen U') (hg : g ∈ U) (hg' : g' ∈ U') :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI : MeasurableSpace Dˣ := borel _
    haveI : BorelSpace Dˣ := ⟨rfl⟩
    haveI := JacquetLanglands.isTopologicalRing F D
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (μ' : Measure Dˣ) [μ'.IsHaarMeasure],
      ∃ (f : SchwartzBruhat (GeneralLinear n F)) (f' : SchwartzBruhat Dˣ),
        IsEllipticSupported (f : GeneralLinear n F → ℂ) ∧
          IsDivisionRegularSupported F D (f' : Dˣ → ℂ) ∧
          AreMatching μ μ' (f : GeneralLinear n F → ℂ) (f' : Dˣ → ℂ) ∧
          Function.support f ⊆ conjugacySaturation U ∧ Function.support f' ⊆ U' ∧
          (∫ x, f x ∂μ) = 1 ∧ (∫ x, f' x ∂μ') = 1 := by
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  have := JacquetLanglands.isTopologicalRing F D
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  intro μ _ μ' _
  obtain ⟨C, hC, hgC, hCsection⟩ := exists_coefficient_neighbourhood hgg'.1 hU hg
  have ho : IsOpen (U' ∩ divisionCoefficientsBelow F D n ⁻¹' C) :=
    hU'.inter (hC.isOpen.preimage
      (continuous_divisionCoefficientsBelow F D hgg'.eq_reducedDegree.symm))
  have hmem : g' ∈ U' ∩ divisionCoefficientsBelow F D n ⁻¹' C := by
    refine ⟨hg', ?_⟩
    change divisionCoefficientsBelow F D n g' ∈ C
    rwa [← hgg'.coefficients_eq]
  obtain ⟨f', hf', hint'⟩ := exists_test_of_integral_one μ' ho hmem
  have hreg : IsDivisionRegularSupported F D (f' : Dˣ → ℂ) := by
    intro x hx
    obtain ⟨y, _, hye, hyc⟩ := hCsection _ (hf' hx).2
    have hp := charpoly_eq_reducedCharpoly_of_coefficients_eq hgg'.eq_reducedDegree.symm hyc
    change (CentralSimple.reducedCharpoly F D (x : D)).Separable
    rw [← hp]
    exact hye.1
  obtain ⟨f₀, hf₀, hm₀⟩ := htransfer F D n hn μ μ' f' hreg
  let c := LocallyConstant.charFn ℂ (hC.preimage
    (continuous_coefficients (R := F) (n := n)))
  let f := multiplyTest c f₀
  have ⟨hf, hm⟩ := hm₀.restrict_coefficients hf₀ hC (fun _ hx => (hf' hx).2)
  have hsat : Function.support f ⊆ conjugacySaturation U := by
    intro x hx
    have hxC : coefficients x ∈ C := by
      by_contra hxC
      apply hx
      change c x * f₀ x = 0
      rw [(LocallyConstant.charFn_eq_zero ℂ x _).2 hxC, zero_mul]
    obtain ⟨y, hy, _, hyc⟩ := hCsection _ hxC
    obtain ⟨t, ht⟩ := exists_conj_of_regular_coefficients_eq (hf x hx).1 hyc.symm
    have heq : x = t * y * t⁻¹ := by
      rw [← ht]
      group
    rw [heq]
    exact conj_mem_conjugacySaturation hy t
  have hmass := hintegral F D n hn μ μ' f f' hf hreg
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    (f'.continuous.integrable_of_hasCompactSupport f'.hasCompactSupport) hm
  exact ⟨f, f', hf, hreg, hm, hsat, fun _ hx => (hf' hx).1, hmass.trans hint', hint'⟩

/-- One matching pair evaluates the split character and every character in a finite division
family at corresponding elements. -/
theorem exists_matching_tests_for_character_values
    (htransfer : DivisionRegularTransferStatement.{u})
    (hintegral : DivisionMatchingIntegralStatement.{u})
    (hn : Module.finrank F D = n ^ 2)
    {g : GeneralLinear n F} {g' : Dˣ} (hgg' : Corresponds F D g g')
    (π : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F)) (hπ : IsAdmissible π.representation)
    {I : Type} [Finite I]
    (τ : I → SmoothRep.{0, u, uW} ℂ Dˣ) (hτ : ∀ i, IsAdmissible (τ i).representation)
    {a : ℂ} {c : I → ℂ} :
    haveI := generalLinear_t2Space F n
    haveI := generalLinear_locallyCompactSpace F n
    haveI := generalLinear_totallyDisconnectedSpace F n
    haveI := units_isTopologicalGroup F D
    haveI := units_t2Space F D
    haveI := units_locallyCompactSpace F D
    haveI := units_totallyDisconnectedSpace F D
    HasCharacterValue π.representation hπ g a →
    (∀ i, HasCharacterValue (τ i).representation (hτ i) g' (c i)) →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI : MeasurableSpace Dˣ := borel _
    haveI : BorelSpace Dˣ := ⟨rfl⟩
    haveI := JacquetLanglands.isTopologicalRing F D
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (μ' : Measure Dˣ) [μ'.IsHaarMeasure],
      ∃ (f : SchwartzBruhat (GeneralLinear n F)) (f' : SchwartzBruhat Dˣ),
        IsEllipticSupported (f : GeneralLinear n F → ℂ) ∧
          IsDivisionRegularSupported F D (f' : Dˣ → ℂ) ∧
          AreMatching μ μ' (f : GeneralLinear n F → ℂ) (f' : Dˣ → ℂ) ∧
          Character.distribution μ π.representation hπ f = a ∧
          ∀ i, Character.distribution μ' (τ i).representation (hτ i) f' = c i := by
  classical
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  have := JacquetLanglands.isTopologicalRing F D
  intro hval hvals μ _ μ' _
  obtain ⟨U, hU, hgU, hUeval⟩ := hval μ
  choose V hV hg'V hVeval using fun i => hvals i μ'
  let W : Set Dˣ := ⋂ i, V i
  have hW : IsOpen W := isOpen_iInter_of_finite hV
  have hg'W : g' ∈ W := Set.mem_iInter.2 hg'V
  obtain ⟨f, f', hf, hf', hmatch, hs, hs', hm, hm'⟩ :=
    exists_normalized_matching_tests htransfer hintegral hn hgg' hU hW hgU hg'W μ μ'
  refine ⟨f, f', hf, hf', hmatch, ?_, fun i => ?_⟩
  · rw [evaluate_saturation hU hUeval f hs, hm, mul_one]
  · rw [hVeval i f' (hs'.trans (Set.iInter_subset V i)), hm', mul_one]

end Langlands.JacquetLanglands
