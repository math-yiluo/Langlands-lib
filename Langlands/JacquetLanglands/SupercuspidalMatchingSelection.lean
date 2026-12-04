import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingStatement
import Langlands.JacquetLanglands.PairScalarCharacter
import Langlands.JacquetLanglands.ScalarTranslationMatching
import Langlands.JacquetLanglands.DivisionCutoffOrthogonality
import Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient

/-! # A matching cuspidal test that selects one division representation -/

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 1600
set_option Elab.async false

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis Langlands.BaseChange Langlands.BaseChange.SupercuspidalCutoff
open Hecke.TestFunction (leftTranslate)

universe u uV uW uR uI

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [IsTopologicalRing D] {n : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear n F

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
local instance : MeasurableSpace Dˣ := borel Dˣ
local instance : BorelSpace Dˣ := ⟨rfl⟩

variable (hn : 0 < n) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure Dˣ) [ν.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ Dˣ W)

omit [CharZero F] in
private theorem exists_cutoff_coefficient_nonzero (hs : GeneralLinear.IsSupercuspidal π)
    (hi : π.IsIrreducible) (χ : Subgroup.center G →* ℂˣ) (hχ : HasCentralCharacterRep π χ) :
    ∃ (v : V) (ℓ : SmoothDual π), ℓ.val v ≠ 0 ∧
      Character.distribution μ π hs.1 (cutoff π ℓ.val hn hs ℓ.2 v) ≠ 0 := by
  let := hi
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  obtain ⟨s, hs₀⟩ := exists_ne (0 : V)
  obtain ⟨ℓ₀, hℓ₀, -, hℓ₀s⟩ := CompactCoefficientSemisimplicity.exists_smooth_dual_separating
    π hs.1.1 ⊥ (a := s) (by
      change s ∉ (⊥ : Submodule ℂ V)
      simpa only [Submodule.mem_bot] using hs₀)
  let ℓ := formDual π ℓ₀ χ μ hn hs hℓ₀ s
  have hℓ : IsSmoothVector π.dual ℓ := isSmoothVector_formDual π ℓ₀ χ μ hn hs hℓ₀ hχ s
  have hI := integral_cutoff_formDual_ne_zero π ℓ₀ χ μ hn hs hℓ₀ hχ s hℓ₀s
  obtain ⟨c, hc⟩ := exists_integratedAction_cutoff_self μ π ℓ hn hs hi hℓ hχ
  have hcs : c s ≠ 0 := by
    intro h0
    have h := Hecke.integratedAction_dual μ π hs.1.1 (cutoff π ℓ hn hs hℓ s) s ℓ
    rw [hc, h0, zero_smul, map_zero] at h
    exact hI h.symm
  refine ⟨s, ⟨ℓ, hℓ⟩, ?_, ?_⟩
  · change form π ℓ₀ χ μ s s ≠ 0
    rw [form_self]
    exact Complex.ofReal_ne_zero.mpr (integral_selfDensity_pos π ℓ₀ χ μ hn hs hℓ₀ s hℓ₀s).ne'
  · exact (distribution_cutoff_self μ π ℓ hn hs hℓ hc hs₀).symm ▸ hcs

variable [T2Space Dˣ] [LocallyCompactSpace Dˣ] [TotallyDisconnectedSpace Dˣ]

include hn in
private theorem exists_matchingTraceFilter {I : Type uI} (ρ : I → SmoothRep.{0, u, uR} ℂ Dˣ)
    (hρ : ∀ i, IsAdmissible (ρ i).representation) (hπ : IsAdmissible π) (a : Fˣ)
    (χ : Subgroup.center G →* ℂˣ) (hχ : HasCentralCharacterRep π χ)
    (χi : I → Subgroup.center Dˣ →* ℂˣ)
    (hχi : ∀ i, HasCentralCharacterRep (ρ i).representation (χi i))
    (s : Finset I) (hsep : ∀ i ∈ s, χ (GeneralLinear.scalarToCenter a) ≠ χi i (divisionScalarCenter F D a))
    (f : SchwartzBruhat G) (f' : SchwartzBruhat Dˣ)
    (hc : HasVanishingConstantTerms (f : G → ℂ))
    (hm : AreMatching μ ν (f : G → ℂ) (f' : Dˣ → ℂ))
    (htr : Character.distribution μ π hπ f ≠ 0) :
    ∃ (g : SchwartzBruhat G) (g' : SchwartzBruhat Dˣ),
      HasVanishingConstantTerms (g : G → ℂ) ∧ AreMatching μ ν (g : G → ℂ) (g' : Dˣ → ℂ) ∧
      Character.distribution μ π hπ g ≠ 0 ∧
      (∀ i ∈ s, Character.distribution ν (ρ i).representation (hρ i) g' = 0) ∧
      ∀ i, Character.distribution ν (ρ i).representation (hρ i) f' = 0 →
        Character.distribution ν (ρ i).representation (hρ i) g' = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, f', hc, hm, htr, by simp, fun _ h => h⟩
  | @insert j s hjs ih =>
    obtain ⟨g, g', hcg, hmg, hπg, hzero, hkeep⟩ :=
      ih (fun i hi => hsep i (Finset.mem_insert_of_mem hi))
    let z := GeneralLinear.scalarToCenter (n := n) a
    let z' := divisionScalarCenter F D a
    let c : ℂ := χi j z'
    let t : SchwartzBruhat G := leftTranslate z.val g - c • g
    let t' : SchwartzBruhat Dˣ := leftTranslate z'.val g' - c • g'
    have ht := (hcg.comp_mul_left z.val⁻¹).sub (hcg.const_mul c)
    have hmt : AreMatching μ ν (t : G → ℂ) (t' : Dˣ → ℂ) :=
      AreMatching.sub_smul hn μ ν (hcg.comp_mul_left z.val⁻¹) hcg
        (hmg.scalarTranslate hn μ ν hcg a) hmg c
    have htc : (χ z : ℂ) - c ≠ 0 :=
      sub_ne_zero.mpr fun he => hsep j (Finset.mem_insert_self j s) (Units.ext he)
    have hπt : Character.distribution μ π hπ t =
        ((χ z : ℂ) - c) * Character.distribution μ π hπ g := by
      change Character.distribution μ π hπ (leftTranslate z.val g - c • g) = _
      rw [map_sub, map_smul, distribution_leftTranslate_of_scalar μ π hπ z.val _ (hχ z),
        smul_eq_mul, sub_mul]
    have hρt (i : I) : Character.distribution ν (ρ i).representation (hρ i) t' =
        ((χi i z' : ℂ) - c) * Character.distribution ν (ρ i).representation (hρ i) g' := by
      change Character.distribution ν (ρ i).representation (hρ i) (leftTranslate z'.val g' - c • g') = _
      rw [map_sub, map_smul, distribution_leftTranslate_of_scalar ν _ (hρ i) z'.val _ (hχi i z'),
        smul_eq_mul, sub_mul]
    refine ⟨t, t', ht, hmt, hπt ▸ mul_ne_zero htc hπg, ?_, ?_⟩
    · intro i hi
      rw [hρt]
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp only [c, sub_self, zero_mul]
      · rw [hzero i hi', mul_zero]
    · intro i hi
      rw [hρt, hkeep i hi, mul_zero]

include hn in
/-- A matching test with split constant terms zero and nonzero trace on the
prescribed supercuspidal representation can select its local division partner
from any finite family of irreducible admissible division representations. -/
theorem exists_supercuspidalMatchingSelection
    (hLM : SupercuspidalCoefficientDivisionMatchingStatement.{u, uV, uW}) {I : Type uI} [Finite I]
    (ρ : I → SmoothRep.{0, u, uR} ℂ Dˣ) (hρ : ∀ i, IsAdmissible (ρ i).representation)
    (hi : ∀ i, (ρ i).representation.IsIrreducible)
    (h : IsJacquetLanglandsPair F D n π τ) (hsq : IsSquareIntegrable π)
    (hs : GeneralLinear.IsSupercuspidal π) :
    ∃ (f : SchwartzBruhat G) (f' : SchwartzBruhat Dˣ),
      HasVanishingConstantTerms (f : G → ℂ) ∧ AreMatching μ ν (f : G → ℂ) (f' : Dˣ → ℂ) ∧
      Character.distribution μ π h.isAdmissible f ≠ 0 ∧
      ∀ i, Character.distribution ν (ρ i).representation (hρ i) f' ≠ 0 →
        Nonempty ((ρ i).representation.Equiv τ) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨χ, -, hχ⟩ := (admissibleSchur_centralCharacter π h.isAdmissible h.isIrreducible).exists
  obtain ⟨χ', -, hχ'⟩ := (admissibleSchur_centralCharacter τ h.isAdmissible_right h.isIrreducible_right).exists
  choose χi hχi using fun i =>
    (admissibleSchur_centralCharacter (ρ i).representation (hρ i) (hi i)).exists
  obtain ⟨v, ℓ, _, hv⟩ := exists_cutoff_coefficient_nonzero hn μ π hs h.isIrreducible χ hχ
  let := h.isIrreducible_right
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) τ.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨k₀, hk₀, -, hk₀w⟩ := CompactCoefficientSemisimplicity.exists_smooth_dual_separating
    τ h.isAdmissible_right.1 ⊥ (a := w) (by
      change w ∉ (⊥ : Submodule ℂ W)
      simpa only [Submodule.mem_bot] using hw)
  let k : SmoothDual τ := (ℓ.val v / k₀ w) • (⟨k₀, hk₀⟩ : SmoothDual τ)
  have hval : ℓ.val v = k.val w := by
    change ℓ.val v = ℓ.val v / k₀ w * k₀ w
    rw [div_mul_cancel₀ _ hk₀w]
  obtain ⟨c, _, hmatch⟩ := hLM F D n hn μ ν π τ h hsq hs
  obtain ⟨hc, hm⟩ := hmatch v ℓ w k hval
  obtain ⟨a, ha⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  let z' := divisionScalarCenter F D a
  have hz' : DivisionCutoff.ord F D z'.val = Module.finrank F D := by
    rw [divisionScalarCenter_val, DivisionCutoff.ord_scalar, ha]
    exact mul_one _
  let s : Finset I := Finset.univ.filter fun i => χ' z' ≠ χi i z'
  have hsep : ∀ i ∈ s, χ (GeneralLinear.scalarToCenter a) ≠ χi i z' := by
    intro i hi'
    rw [h.scalarCharacter_eq hχ hχ' a]
    exact (Finset.mem_filter.mp hi').2
  obtain ⟨g, g', hg, hmg, ht, hzero, hkeep⟩ := exists_matchingTraceFilter hn μ ν π ρ hρ
    h.isAdmissible a χ hχ χi (fun i => (hχi i).2) s hsep _ _ hc hm hv
  refine ⟨g, g', hg, hmg, ht, fun i hne => ?_⟩
  by_contra hnot
  let : IsEmpty ((ρ i).representation.Equiv τ) := ⟨fun e => hnot ⟨e⟩⟩
  by_cases hi' : i ∈ s
  · exact hne (hzero i hi')
  · have hval' : χ' z' = χi i z' := by
      by_contra hne'
      exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩)
    apply hne (hkeep i ?_)
    change Character.distribution ν (ρ i).representation (hρ i)
      (c • DivisionCutoff.cutoff F D τ h.isAdmissible_right.1 w k) = 0
    rw [map_smul, DivisionCutoff.distribution_cutoff_eq_zero_of_uniformizer_eq F D ν τ
      (ρ i).representation h.isAdmissible_right (hρ i) h.isIrreducible_right (hi i) hz' hχ'
      (hχi i).2 hval' inferInstance w k, smul_zero]

end Langlands.JacquetLanglands
