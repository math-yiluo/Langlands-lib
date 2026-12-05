import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement
import Langlands.JacquetLanglands.PairScalarCharacter
import Langlands.JacquetLanglands.ScalarTranslationMatching
import Langlands.JacquetLanglands.DivisionCutoffOrthogonality
import Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient
import Langlands.BaseChange.EllipticCharacterCentralProduct

/-! # A matching cuspidal test selecting a supercuspidal pair on both sides

For a supercuspidal square-integrable `π` of `GL_n(F)` with Jacquet–Langlands partner `τ`, and
finite families of irreducible admissible representations of `Dˣ` and of `GL_n(F)`, a matching
pair `(f, f')` with `f` of vanishing constant terms whose traces vanish on the members not
equivalent to `τ`, respectively `π`, and satisfy `tr π(f) = (-1)^(n-1) tr τ(f') ≠ 0`. See the
paired Markdown. -/

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 1600

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis Langlands.BaseChange Langlands.BaseChange.SupercuspidalCutoff
open Hecke.TestFunction (leftTranslate)

universe u uV uW uR uI uS uL

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [IsTopologicalRing D] {n : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear n F

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
private local instance : MeasurableSpace Dˣ := borel Dˣ
private local instance : BorelSpace Dˣ := ⟨rfl⟩

variable (hn : 0 < n) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure Dˣ) [ν.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ Dˣ W)

omit [CharZero F] in
private theorem exists_cutoff_coefficient_ne_zero (hs : GeneralLinear.IsSupercuspidal π)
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

/-- The factor by which the filter steps `S` multiply the trace of a representation of
`GL_n(F)` with central character `χ₁`. -/
private def splitFilterFactor (S : Finset (Fˣ × ℂ)) (χ₁ : Subgroup.center G →* ℂˣ) : ℂ :=
  ∏ x ∈ S, ((χ₁ (GeneralLinear.scalarToCenter x.1) : ℂ) - x.2)

/-- The factor by which the filter steps `S` multiply the trace of a representation of `Dˣ`
with central character `χ₁`. -/
private def divisionFilterFactor (S : Finset (Fˣ × ℂ)) (χ₁ : Subgroup.center Dˣ →* ℂˣ) : ℂ :=
  ∏ x ∈ S, ((χ₁ (divisionScalarCenter F D x.1) : ℂ) - x.2)

variable [T2Space Dˣ] [LocallyCompactSpace Dˣ] [TotallyDisconnectedSpace Dˣ]

omit [CharZero F] in
private theorem distribution_scalarStep {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ G X) (hρ : IsAdmissible ρ) (χ₁ : Subgroup.center G →* ℂˣ)
    (hχ₁ : HasCentralCharacterRep ρ χ₁) (b : Fˣ) (c : ℂ) (g : SchwartzBruhat G) :
    Character.distribution μ ρ hρ (leftTranslate (GeneralLinear.scalar b) g - c • g) =
      ((χ₁ (GeneralLinear.scalarToCenter b) : ℂ) - c) * Character.distribution μ ρ hρ g := by
  have e := distribution_leftTranslate_of_scalar μ ρ hρ (GeneralLinear.scalar b) _
    (hχ₁ (GeneralLinear.scalarToCenter b)) g
  rw [map_sub, map_smul, e, smul_eq_mul, sub_mul]

omit [CharZero F] in
private theorem distribution_divisionScalarStep {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ Dˣ X) (hρ : IsAdmissible ρ) (χ₁ : Subgroup.center Dˣ →* ℂˣ)
    (hχ₁ : HasCentralCharacterRep ρ χ₁) (b : Fˣ) (c : ℂ) (g : SchwartzBruhat Dˣ) :
    Character.distribution ν ρ hρ (leftTranslate (Units.map (algebraMap F D) b) g - c • g) =
      ((χ₁ (divisionScalarCenter F D b) : ℂ) - c) * Character.distribution ν ρ hρ g := by
  have e := distribution_leftTranslate_of_scalar ν ρ hρ (Units.map (algebraMap F D) b) _
    (hχ₁ (divisionScalarCenter F D b)) g
  rw [map_sub, map_smul, e, smul_eq_mul, sub_mul]

include hn in
/-- Iterated scalar filters: replacing `(g, g')` by `(z g - c g, z' g' - c g')` for the scalar
`z`, `z'` of `b` keeps matching and vanishing constant terms and multiplies every trace by
`χ₁(z) - c`. -/
private theorem exists_scalarFilter {I : Type uI} (ρ : I → SmoothRep.{0, u, uR} ℂ Dˣ)
    (hρ : ∀ i, IsAdmissible (ρ i).representation) (χi : I → Subgroup.center Dˣ →* ℂˣ)
    (hχi : ∀ i, HasCentralCharacterRep (ρ i).representation (χi i))
    {L : Type uL} (σ : L → SmoothRep.{0, u, uS} ℂ G)
    (hσ : ∀ l, IsAdmissible (σ l).representation) (χl : L → Subgroup.center G →* ℂˣ)
    (hχl : ∀ l, HasCentralCharacterRep (σ l).representation (χl l))
    (hπ : IsAdmissible π) (χ : Subgroup.center G →* ℂˣ) (hχ : HasCentralCharacterRep π χ)
    (hτ : IsAdmissible τ) (χ' : Subgroup.center Dˣ →* ℂˣ) (hχ' : HasCentralCharacterRep τ χ')
    (S : Finset (Fˣ × ℂ)) (f : SchwartzBruhat G) (f' : SchwartzBruhat Dˣ)
    (hc : HasVanishingConstantTerms (f : G → ℂ))
    (hm : AreMatching μ ν (f : G → ℂ) (f' : Dˣ → ℂ)) :
    ∃ (g : SchwartzBruhat G) (g' : SchwartzBruhat Dˣ),
      HasVanishingConstantTerms (g : G → ℂ) ∧ AreMatching μ ν (g : G → ℂ) (g' : Dˣ → ℂ) ∧
      Character.distribution μ π hπ g =
        splitFilterFactor S χ * Character.distribution μ π hπ f ∧
      Character.distribution ν τ hτ g' =
        divisionFilterFactor S χ' * Character.distribution ν τ hτ f' ∧
      (∀ i, Character.distribution ν (ρ i).representation (hρ i) g' =
        divisionFilterFactor S (χi i) * Character.distribution ν (ρ i).representation (hρ i) f') ∧
      ∀ l, Character.distribution μ (σ l).representation (hσ l) g =
        splitFilterFactor S (χl l) * Character.distribution μ (σ l).representation (hσ l) f := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨f, f', hc, hm, by simp [splitFilterFactor], by simp [divisionFilterFactor],
      fun i => by simp [divisionFilterFactor], fun l => by simp [splitFilterFactor]⟩
  | @insert x S hxS ih =>
    obtain ⟨g, g', hcg, hmg, hπg, hτg, hρg, hσg⟩ := ih
    refine ⟨leftTranslate (GeneralLinear.scalar x.1) g - x.2 • g,
      leftTranslate (Units.map (algebraMap F D) x.1) g' - x.2 • g',
      (hcg.comp_mul_left _).sub (hcg.const_mul x.2),
      AreMatching.sub_smul hn μ ν (hcg.comp_mul_left _) hcg (hmg.scalarTranslate hn μ ν hcg x.1)
        hmg x.2, ?_, ?_, fun i => ?_, fun l => ?_⟩
    · rw [distribution_scalarStep μ π hπ χ hχ, hπg, splitFilterFactor, splitFilterFactor,
        Finset.prod_insert hxS, mul_assoc]
    · rw [distribution_divisionScalarStep ν τ hτ χ' hχ', hτg, divisionFilterFactor,
        divisionFilterFactor, Finset.prod_insert hxS, mul_assoc]
    · rw [distribution_divisionScalarStep ν (ρ i).representation (hρ i) (χi i) (hχi i), hρg i,
        divisionFilterFactor, divisionFilterFactor, Finset.prod_insert hxS, mul_assoc]
    · rw [distribution_scalarStep μ (σ l).representation (hσ l) (χl l) (hχl l), hσg l,
        splitFilterFactor, splitFilterFactor, Finset.prod_insert hxS, mul_assoc]

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A character of the centre of `GL_n(F)` is determined by its values on the scalars. -/
private theorem exists_scalar_ne {χ₁ χ₂ : Subgroup.center G →* ℂˣ} (hne : χ₁ ≠ χ₂) :
    ∃ b : Fˣ, χ₁ (GeneralLinear.scalarToCenter b) ≠ χ₂ (GeneralLinear.scalarToCenter b) := by
  by_contra! h
  apply hne
  ext z
  have hz : (z : G) ∈ (Matrix.GeneralLinearGroup.scalar (Fin n) :
      Fˣ →* GeneralLinear n F).range := by
    rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact z.2
  obtain ⟨b, hb⟩ := hz
  have hzb : GeneralLinear.scalarToCenter b = z := Subtype.ext hb
  rw [← hzb, h b]

include hn in
/-- **Selection of a supercuspidal pair on both sides.** Let `π` be a square-integrable
supercuspidal representation of `GL_n(F)` with Jacquet–Langlands partner `τ`, and let `ρ`, `σ`
be finite families of irreducible admissible representations of `Dˣ` and `GL_n(F)`. Assuming
`SupercuspidalCoefficientDivisionMatchingTraceStatement`, there is a matching pair `(f, f')`,
with `f` of vanishing constant terms, such that `tr τ(f') ≠ 0`,
`tr π(f) = (-1)^(n-1) tr τ(f')`, `tr ρ_i(f') = 0` unless `ρ_i ≃ τ`, and `tr σ_l(f) = 0`
unless `σ_l ≃ π`. -/
theorem exists_supercuspidalMatchingTraceSelection
    (hNM : SupercuspidalCoefficientDivisionMatchingTraceStatement.{u, uV, uW})
    {I : Type uI} [Finite I] (ρ : I → SmoothRep.{0, u, uR} ℂ Dˣ)
    (hρ : ∀ i, IsAdmissible (ρ i).representation) (hi : ∀ i, (ρ i).representation.IsIrreducible)
    {L : Type uL} [Finite L] (σ : L → SmoothRep.{0, u, uS} ℂ G)
    (hσ : ∀ l, IsAdmissible (σ l).representation) (hσi : ∀ l, (σ l).representation.IsIrreducible)
    (h : IsJacquetLanglandsPair F D n π τ) (hsq : IsSquareIntegrable π)
    (hs : GeneralLinear.IsSupercuspidal π) :
    ∃ (f : SchwartzBruhat G) (f' : SchwartzBruhat Dˣ),
      HasVanishingConstantTerms (f : G → ℂ) ∧ AreMatching μ ν (f : G → ℂ) (f' : Dˣ → ℂ) ∧
      Character.distribution ν τ h.isAdmissible_right f' ≠ 0 ∧
      Character.distribution μ π h.isAdmissible f =
        (-1) ^ (n - 1) * Character.distribution ν τ h.isAdmissible_right f' ∧
      (∀ i, IsEmpty ((ρ i).representation.Equiv τ) →
        Character.distribution ν (ρ i).representation (hρ i) f' = 0) ∧
      ∀ l, IsEmpty ((σ l).representation.Equiv π) →
        Character.distribution μ (σ l).representation (hσ l) f = 0 := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite L
  -- central characters
  obtain ⟨χ, -, hχ⟩ := (admissibleSchur_centralCharacter π h.isAdmissible h.isIrreducible).exists
  obtain ⟨χ', -, hχ'⟩ :=
    (admissibleSchur_centralCharacter τ h.isAdmissible_right h.isIrreducible_right).exists
  choose χi hχi using fun i =>
    (admissibleSchur_centralCharacter (ρ i).representation (hρ i) (hi i)).exists
  choose χl hχl using fun l =>
    (admissibleSchur_centralCharacter (σ l).representation (hσ l) (hσi l)).exists
  -- the coefficient and the matching cutoff pair
  obtain ⟨v, ℓ, _, hv⟩ := exists_cutoff_coefficient_ne_zero hn μ π hs h.isIrreducible χ hχ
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
  obtain ⟨a, _, hmatch⟩ := hNM F D n hn μ ν π τ h hsq hs
  obtain ⟨hc, hm, htr⟩ := hmatch v ℓ w k hval
  set f := cutoff π ℓ.val hn hs ℓ.2 v with hf
  set f' := a • DivisionCutoff.cutoff F D τ h.isAdmissible_right.1 w k with hf'
  -- the scalar of order one
  obtain ⟨ϖ, hϖ⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  let z' := divisionScalarCenter F D ϖ
  have hz' : DivisionCutoff.ord F D z'.val = Module.finrank F D := by
    rw [divisionScalarCenter_val, DivisionCutoff.ord_scalar, hϖ]
    exact mul_one _
  -- the filter steps
  have hsep : ∀ l, χl l ≠ χ → ∃ b : Fˣ,
      χl l (GeneralLinear.scalarToCenter b) ≠ χ (GeneralLinear.scalarToCenter b) :=
    fun l hl => exists_scalar_ne hl
  choose! b hb using hsep
  let S₁ : Finset (Fˣ × ℂ) := (Finset.univ.filter fun i => χ' z' ≠ χi i z').image
    fun i => (ϖ, (χi i z' : ℂ))
  let S₂ : Finset (Fˣ × ℂ) := (Finset.univ.filter fun l => χl l ≠ χ).image
    fun l => (b l, (χl l (GeneralLinear.scalarToCenter (b l)) : ℂ))
  let S := S₁ ∪ S₂
  have hSχ : ∀ x ∈ S, (χ (GeneralLinear.scalarToCenter x.1) : ℂ) - x.2 ≠ 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
      rw [sub_ne_zero, h.scalarCharacter_eq hχ hχ' ϖ]
      intro he
      exact (Finset.mem_filter.mp hi').2 (Units.ext he)
    · obtain ⟨l, hl', rfl⟩ := Finset.mem_image.mp hx
      rw [sub_ne_zero]
      intro he
      exact hb l (Finset.mem_filter.mp hl').2 (Units.ext he.symm)
  have hfac : splitFilterFactor S χ = divisionFilterFactor S χ' := by
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [h.scalarCharacter_eq hχ hχ' x.1]
  have hfac0 : splitFilterFactor S χ ≠ 0 := Finset.prod_ne_zero_iff.mpr hSχ
  obtain ⟨g, g', hcg, hmg, hπg, hτg, hρg, hσg⟩ := exists_scalarFilter hn μ ν π τ ρ hρ χi
    (fun i => (hχi i).2) σ hσ χl (fun l => (hχl l).2) h.isAdmissible χ hχ
    h.isAdmissible_right χ' hχ' S f f' hc hm
  have hτf : Character.distribution ν τ h.isAdmissible_right f' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htr
    exact hv htr
  refine ⟨g, g', hcg, hmg, ?_, ?_, fun i hne => ?_, fun l hne => ?_⟩
  · rw [hτg, ← hfac]
    exact mul_ne_zero hfac0 hτf
  · rw [hπg, hτg, htr, ← hfac]
    ring
  · rw [hρg i]
    by_cases hiS : χ' z' = χi i z'
    · have h0 : Character.distribution ν (ρ i).representation (hρ i) f' = 0 := by
        rw [hf', map_smul, DivisionCutoff.distribution_cutoff_eq_zero_of_uniformizer_eq F D ν τ
          (ρ i).representation h.isAdmissible_right (hρ i) h.isIrreducible_right (hi i) hz' hχ'
          (hχi i).2 hiS hne w k, smul_zero]
      rw [h0, mul_zero]
    · have hmem : ((ϖ, (χi i z' : ℂ)) : Fˣ × ℂ) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩)
      have h0 : divisionFilterFactor S (χi i) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      rw [h0, zero_mul]
  · rw [hσg l]
    by_cases hlS : χl l = χ
    · have h0 : Character.distribution μ (σ l).representation (hσ l) f = 0 :=
        distribution_cutoff_eq_zero μ π ℓ.val hn hs h.isIrreducible ℓ.2 hχ
          (σ l).representation (hσ l) (hσi l) (hlS ▸ (hχl l).2) hne v
      rw [h0, mul_zero]
    · have hmem : ((b l, (χl l (GeneralLinear.scalarToCenter (b l)) : ℂ)) : Fˣ × ℂ) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlS⟩, rfl⟩)
      have h0 : splitFilterFactor S (χl l) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      rw [h0, zero_mul]

end Langlands.JacquetLanglands
