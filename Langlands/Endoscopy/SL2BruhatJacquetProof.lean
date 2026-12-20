import Langlands.Endoscopy.SL2BruhatJacquet
import Langlands.Endoscopy.SL2JacquetProof
import Langlands.Representation.Jacquet.HaarCoinvariantsDimensionProof
import Langlands.Representation.Hecke.TestFunction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # The two Bruhat terms of the Jacquet module of an SL₂ principal series -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SplitExistence
open Langlands.Endoscopy.TateRecovery

namespace Langlands.Endoscopy.SL2

universe u

namespace BruhatJacquet

variable {F : Type u} [Field F]

private theorem unipotent_eq_upper (n : unipotent F) : ∃ t : F, n.val = sl2Upper t := by
  obtain ⟨p, hp, h⟩ := n.property
  change first F p = 1 at hp
  change p.val = n.val at h
  have h₀ : p.val 0 0 = 1 := congrArg Units.val hp
  have h₁ : p.val 1 1 = 1 := congrArg (fun a : Fˣ => (a⁻¹ : Fˣ).val) hp
  rw [← h]
  refine ⟨p.val 0 1, ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sl2Upper, h₀, h₁, show p.val 1 0 = 0 from p.property]

variable [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  (χ : Quasicharacter F) (s : ℂ)

private abbrev J := Jacquet.Coinvariants (principalSeries χ s) (unipotent F)
private abbrev proj := Jacquet.mk (principalSeries χ s) (unipotent F)

private theorem asSection (f : Sections χ s) : IsSection χ s (sectionValue f) := ⟨f, rfl⟩

private theorem ext_chart {f g : Sections χ s}
    (he : ∀ b, sectionValue f (chart b) = sectionValue g (chart b)) : f = g :=
  sectionValue_injective χ s (section_ext χ s (asSection χ s f) (asSection χ s g) he)

private def ev : J χ s →ₗ[ℂ] ℂ :=
  Jacquet.lift (principalSeries χ s) (unipotent F)
    { toFun := fun f => sectionValue f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (by
        intro n
        apply LinearMap.ext
        intro f
        obtain ⟨t, ht⟩ := unipotent_eq_upper n
        change sectionValue f (1 * n.val) = sectionValue f 1
        rw [ht, one_mul, ← mul_one (sl2Upper t), (asSection χ s f).upper_mul])

private theorem ev_diag (a : Fˣ) (x : J χ s) :
    ev χ s (borelAction (principalSeries χ s) (upper a 0) x) =
      (χ a : ℂ) * absPower a (s + 1) * ev χ s x := by
  obtain ⟨f, rfl⟩ := Jacquet.mk_surjective _ _ x
  change sectionValue f (1 * (sl2Diag a * sl2Upper 0)) =
    (χ a : ℂ) * absPower a (s + 1) * sectionValue f 1
  simpa only [one_mul, mul_one] using (asSection χ s f).covariant a 0 1

private def extendTest : SchwartzBruhat F →ₗ[ℂ] Sections χ s where
  toFun φ := (test_isSection χ s φ).choose
  map_add' φ ψ := by
    apply ext_chart χ s
    intro b
    change sectionValue (test_isSection χ s (φ + ψ)).choose (chart b) =
      sectionValue (test_isSection χ s φ).choose (chart b) +
      sectionValue (test_isSection χ s ψ).choose (chart b)
    simp only [Exists.choose_spec (test_isSection χ s _), test_chart]
    rfl
  map_smul' c φ := by
    apply ext_chart χ s
    intro b
    change sectionValue (test_isSection χ s (c • φ)).choose (chart b) =
      c • sectionValue (test_isSection χ s φ).choose (chart b)
    simp only [Exists.choose_spec (test_isSection χ s _), test_chart]
    rfl

private theorem extend_chart (φ : SchwartzBruhat F) (x : F) :
    sectionValue (extendTest χ s φ) (chart x) = φ x :=
  (congrFun (test_isSection χ s φ).choose_spec (chart x)).trans (test_chart χ s φ x)

private theorem extend_one (φ : SchwartzBruhat F) :
    sectionValue (extendTest χ s φ) 1 = 0 := by
  rw [show sectionValue (extendTest χ s φ) = test χ s φ from (test_isSection χ s φ).choose_spec]
  simp [test]

private abbrev translations (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F] :=
  GroupAction.leftTests (G := Multiplicative F)

private def additiveTest (φ : SchwartzBruhat (Multiplicative F)) : SchwartzBruhat F :=
  ⟨fun x => φ (Multiplicative.ofAdd x), φ.property⟩

private def openCell : Jacquet.Coinvariants (translations F) ⊤ →ₗ[ℂ] J χ s :=
  Jacquet.lift (translations F) ⊤ ((proj χ s).comp (extendTest χ s)) (by
    intro n
    apply LinearMap.ext
    intro φ
    let t : F := -n.val.toAdd
    have he : extendTest χ s (additiveTest (translations F n.val φ)) =
        principalSeries χ s (sl2Upper t) (extendTest χ s (additiveTest φ)) := by
      apply ext_chart χ s
      intro b
      change sectionValue (extendTest χ s (additiveTest (translations F n.val φ))) (chart b) =
        sectionValue (extendTest χ s (additiveTest φ)) (chart b * sl2Upper t)
      rw [chart_mul_upper, extend_chart, extend_chart, add_comm b t]
      rfl
    change proj χ s (extendTest χ s (additiveTest (translations F n.val φ))) =
      proj χ s (extendTest χ s (additiveTest φ))
    rw [he]
    exact Jacquet.mk_apply_subgroup _ _ ⟨sl2Upper t, sl2Upper_mem_unipotent t⟩ _)

private theorem openCell_exact : Function.Exact (openCell χ s) (ev χ s) := by
  intro x
  constructor
  · obtain ⟨f, rfl⟩ := Jacquet.mk_surjective _ _ x
    intro hf
    obtain ⟨φ, hφ⟩ := (family F χ).1 s _ (asSection χ s f) hf
    let ψ : SchwartzBruhat (Multiplicative F) := ⟨fun x => φ x.toAdd, φ.property⟩
    refine ⟨Jacquet.mk (translations F) ⊤ ψ, ?_⟩
    change proj χ s (extendTest χ s φ) = proj χ s f
    exact congrArg (proj χ s) (sectionValue_injective χ s
      ((test_isSection χ s φ).choose_spec.trans hφ.symm))
  · rintro ⟨q, rfl⟩
    obtain ⟨φ, rfl⟩ := Jacquet.mk_surjective _ _ q
    exact extend_one χ s (additiveTest φ)

private theorem translations_finrank (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] :
    Module.finrank ℂ (Jacquet.Coinvariants (translations F) ⊤) = 1 := by
  let : T2Space (Multiplicative F) := LocalFieldTopology.t2Space F
  let : LocallyCompactSpace (Multiplicative F) := inferInstanceAs (LocallyCompactSpace F)
  let : TotallyDisconnectedSpace (Multiplicative F) := LocalFieldTopology.totallyDisconnectedSpace F
  exact Jacquet.haarCoinvariantsDimension (Multiplicative F)

private theorem ev_surj (φ : SchwartzBruhat F) (hφ : φ 0 = 1) :
    Function.Surjective (ev χ s) := by
  let v := proj χ s (principalSeries χ s (chart 0) (extendTest χ s φ))
  have hv : ev χ s v = 1 := by
    change sectionValue (extendTest χ s φ) (1 * chart 0) = 1
    rw [one_mul, extend_chart, hφ]
  intro c
  exact ⟨c • v, by rw [map_smul, hv, smul_eq_mul, mul_one]⟩

private theorem dimensions {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] ℂ)
    (hi : Module.finrank ℂ U = 1) (he : Function.Exact i p) (hp : Function.Surjective p)
    (v : V) (hv : v ≠ 0) (hv' : p v = 0) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V = 2 ∧
      ∀ x, p x = 0 → ∃ c : ℂ, c • v = x := by
  let : FiniteDimensional ℂ U := .of_finrank_pos (by rw [hi]; exact zero_lt_one)
  let : FiniteDimensional ℂ V := Module.Finite.of_exact he hp
  let w : LinearMap.ker p := ⟨v, hv'⟩
  have hw : w ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have hk : Module.finrank ℂ (LinearMap.ker p) = 1 := by
    have hpos : 0 < Module.finrank ℂ (LinearMap.ker p) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨w, hw⟩
    have hle : Module.finrank ℂ (LinearMap.ker p) ≤ 1 := by
      rw [LinearMap.exact_iff.mp he]
      exact i.finrank_range_le.trans hi.le
    exact le_antisymm hle hpos
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [← p.finrank_range_add_finrank_ker, hk, LinearMap.range_eq_top.mpr hp, finrank_top,
      Module.finrank_self]
  · intro x hx
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp hk ⟨x, hx⟩
    exact ⟨c, congrArg Subtype.val hc⟩

section Integration

variable [MeasurableSpace F] [BorelSpace F] (μ : AdditiveHaarMeasure F)

private theorem test_nonzero :
    ∃ φ : SchwartzBruhat F, φ 0 = 1 ∧ (∫ b, φ b ∂μ.measure) ≠ 0 := by
  let := LocalFieldTopology.totallyDisconnectedSpace F
  obtain ⟨U, h₀, ho, hc, -⟩ := Langlands.Topology.isLocallyProfinite_of_mathlib.2
    (0 : F) Set.univ Filter.univ_mem
  have hU : IsClopen U := ⟨hc.isClosed, ho⟩
  refine ⟨Hecke.TestFunction.characteristic hU hc, ?_, ?_⟩
  · rw [Hecke.TestFunction.characteristic_apply, Set.indicator_of_mem h₀]
  · simp only [Hecke.TestFunction.characteristic_apply]
    rw [integral_indicator_const _ ho.measurableSet, Complex.real_smul, mul_one, measureReal_def]
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (ho.measure_pos μ.measure ⟨0, h₀⟩).ne'
      hc.measure_ne_top).ne'

private theorem integrable_open (f : Sections χ s) (hf : ev χ s (proj χ s f) = 0) :
    Integrable (fun b => sectionValue f (chart b)) μ.measure := by
  obtain ⟨φ, hφ⟩ := (family F χ).1 s _ (asSection χ s f) hf
  simp_rw [hφ, test_chart]
  exact integrable_of_mem μ φ.property

private theorem integral_generator (n : unipotent F) (f : Sections χ s) :
    (∫ b, sectionValue (principalSeries χ s n.val f - f) (chart b) ∂μ.measure) = 0 := by
  obtain ⟨t, ht⟩ := unipotent_eq_upper n
  obtain ⟨φ, -, hφ⟩ := exists_difference_chart (family F χ) (asSection χ s f) t
  have he : (fun b => sectionValue f (chart b) - sectionValue f (chart (b + t))) =
      (φ : F → ℂ) := by
    funext b
    rw [← hφ, difference, chart_mul_upper]
  have hc : HasCompactSupport (fun b => sectionValue f (chart b) -
      sectionValue f (chart (b + t))) := he.symm ▸ SchwartzBruhat.hasCompactSupport φ
  have hz := integral_sub_translate_eq_zero μ (asSection χ s f).continuous_chart t hc
  change (∫ b, sectionValue f (chart b * n.val) - sectionValue f (chart b) ∂μ.measure) = 0
  have hrev (b : F) : sectionValue f (chart b * n.val) - sectionValue f (chart b) =
      -(sectionValue f (chart b) - sectionValue f (chart (b + t))) := by
    rw [ht, chart_mul_upper, neg_sub]
  simp_rw [hrev]
  rw [integral_neg, hz, neg_zero]

/-- Relations in the full induction have integral zero on the open cell. -/
private theorem integral_relation (f : Sections χ s) (hf : proj χ s f = 0) :
    (∫ b, sectionValue f (chart b) ∂μ.measure) = 0 := by
  have h := (Jacquet.mk_eq_zero _ _ f).mp hf
  rw [Jacquet.relations_eq_span] at h
  have hi (v : Sections χ s) (hv : v ∈ Jacquet.relations (principalSeries χ s) (unipotent F)) :
      Integrable (fun b => sectionValue v (chart b)) μ.measure := by
    apply integrable_open χ s μ
    rw [show proj χ s v = 0 from (Jacquet.mk_eq_zero _ _ _).mpr hv, map_zero]
  clear hf
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨n, v⟩, rfl⟩ := h
    exact integral_generator χ s μ n v
  | zero => exact integral_zero F ℂ
  | add v w hv hw h₁ h₂ =>
    change (∫ b, sectionValue v (chart b) + sectionValue w (chart b) ∂μ.measure) = 0
    rw [integral_add (hi v hv) (hi w hw), h₁, h₂, add_zero]
  | smul c v _ h =>
    change (∫ b, c • sectionValue v (chart b) ∂μ.measure) = 0
    rw [integral_smul, h, smul_zero]

private theorem integral_diag (a : Fˣ) (f : Sections χ s) :
    (∫ b, sectionValue (principalSeries χ s (upper a 0).val f) (chart b) ∂μ.measure) =
      (χ a⁻¹ : ℂ) * absPower a (1 - s) * ∫ b, sectionValue f (chart b) ∂μ.measure := by
  have h := intertwine_covariant μ (asSection χ s f) a 0 1
  simp only [intertwine, mul_one, neg_add_eq_sub, map_inv] at h ⊢
  exact h

private theorem generator_action (φ : SchwartzBruhat F) (hφ : (∫ b, φ b ∂μ.measure) ≠ 0)
    (a : Fˣ) (c : ℂ) (hc : c • proj χ s (extendTest χ s φ) =
      borelAction (principalSeries χ s) (upper a 0) (proj χ s (extendTest χ s φ))) :
    c = (χ a⁻¹ : ℂ) * absPower a (1 - s) := by
  let f := extendTest χ s φ
  let g := principalSeries χ s (upper a 0).val f
  have hf : ev χ s (proj χ s f) = 0 := extend_one χ s φ
  have hcg : proj χ s (c • f) = proj χ s g := (map_smul (proj χ s) c f).trans hc
  have hcf : ev χ s (proj χ s (c • f)) = 0 := by rw [map_smul, map_smul, hf, smul_zero]
  have hg : ev χ s (proj χ s g) = 0 := hcg ▸ hcf
  have hz := integral_relation χ s μ (c • f - g) (by rw [map_sub, hcg, sub_self])
  change (∫ b, sectionValue (c • f) (chart b) - sectionValue g (chart b) ∂μ.measure) = 0 at hz
  rw [integral_sub (integrable_open χ s μ _ hcf) (integrable_open χ s μ _ hg),
    sub_eq_zero] at hz
  change (∫ b, c * sectionValue f (chart b) ∂μ.measure) =
    ∫ b, sectionValue (principalSeries χ s (upper a 0).val f) (chart b) ∂μ.measure at hz
  rw [integral_const_mul, integral_diag] at hz
  simp only [f, extend_chart] at hz
  exact mul_right_cancel₀ hφ hz

end Integration
end BruhatJacquet

open BruhatJacquet in
set_option maxHeartbeats 600000 in
/-- Each graded piece of the Bruhat filtration of the unnormalized Jacquet module is a line. -/
theorem bruhatJacquet (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] : BruhatJacquetStatement F := by
  intro χ s
  let := borel F
  let : BorelSpace F := ⟨rfl⟩
  let μ := normalizedAdditiveHaar F (Classical.choice inferInstance)
  obtain ⟨φ, h₀, hφ⟩ := test_nonzero μ
  let v := proj χ s (extendTest χ s φ)
  have hv : v ≠ 0 := by
    intro h
    have hz := integral_relation χ s μ (extendTest χ s φ) h
    simp only [extend_chart] at hz
    exact hφ hz
  have hv' : ev χ s v = 0 := extend_one χ s φ
  obtain ⟨hfin, hrank, hspan⟩ := dimensions (openCell χ s) (ev χ s) (translations_finrank F)
    (openCell_exact χ s) (ev_surj χ s φ h₀) v hv hv'
  refine ⟨hfin, hrank, ev χ s, fun _ => rfl, ev_diag χ s, ?_⟩
  intro a x hx
  obtain ⟨c, hc⟩ := hspan (borelAction (principalSeries χ s) (upper a 0) v)
    (by rw [ev_diag, hv', mul_zero])
  rw [generator_action χ s μ φ hφ a c hc] at hc
  obtain ⟨d, rfl⟩ := hspan x hx
  rw [map_smul, ← hc, smul_comm]

end Langlands.Endoscopy.SL2
