import Langlands.HarmonicAnalysis.Distribution.SingleClassDistribution
import Langlands.HarmonicAnalysis.Distribution.RenardHaarDensityProof
import Langlands.Representation.Hecke.ClassPowerSeparation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Detecting invariant distributions on a class by Haar integrals -/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Set MeasureTheory MeasureTheory.Measure Hecke.TestFunction Shimura.LevelHecke

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- Tests whose Haar integrals vanish over every sufficiently small invariant
clopen neighborhood of the class of `x`. -/
def classCutoffKernel (x : G) : Submodule ℂ (SchwartzBruhat G) where
  carrier := {f | ∃ U, ClassClopen U ∧ x ∈ U ∧
    ∀ V, ∀ hv : ClassClopen V, x ∈ V → V ⊆ U → density μ (LocallyConstant.charFn ℂ hv.clopen) f = 0}
  zero_mem' := ⟨univ, ⟨isClopen_univ, by simp⟩, mem_univ _, fun _ _ _ _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨U, hu, hx, hf⟩ ⟨W, hw, hx', hg⟩
    refine ⟨U ∩ W, hu.inter hw, ⟨hx, hx'⟩, ?_⟩
    intro V hv hxv hsub
    rw [map_add, hf V hv hxv (hsub.trans inter_subset_left),
      hg V hv hxv (hsub.trans inter_subset_right), add_zero]
  smul_mem' := by
    rintro c f ⟨U, hu, hx, hf⟩
    refine ⟨U, hu, hx, ?_⟩
    intro V hv hxv hsub
    rw [map_smul, hf V hv hxv hsub, smul_zero]

variable {R : Set G} {x : G}

omit [MeasurableSpace G] [BorelSpace G] in
private theorem class_closed (hR : HasClassSeparation R) (hx : x ∈ R) :
    IsClosed {y | IsConj x y} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨V, hv, h, h'⟩ := (hR x hx).2 y hy
  exact ⟨Vᶜ, fun _ hz hc => hz ((hv.const hc).mp h), hv.clopen.compl.isOpen, h'⟩

theorem mem_classCutoffKernel_of_zero_on_class (hR : HasClassSeparation R) (hx : x ∈ R)
    {f : SchwartzBruhat G} (hf : ∀ y, IsConj x y → f y = 0) : f ∈ classCutoffKernel μ x := by
  obtain ⟨U, hu, hxu, _, hd⟩ := hR.avoid hx (isCompact_support f) (fun y hy h => hy (hf y h))
  refine ⟨U, hu, hxu, ?_⟩
  intro V hv _ hsub
  rw [density_apply]
  have hz : (fun y => LocallyConstant.charFn ℂ hv.clopen y * f y) = (0 : G → ℂ) := by
    funext y
    by_cases h : y ∈ V
    · have he : f y = 0 := not_ne_iff.mp (fun hne => disjoint_left.mp hd (hsub h) hne)
      simp [he]
    · rw [(LocallyConstant.charFn_eq_zero ℂ y hv.clopen).mpr h, zero_mul]
      rfl
  rw [hz]
  exact integral_zero _ _

variable [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
  [SigmaCompactSpace G] [IsMulLeftInvariant μ] [IsMulRightInvariant μ]

omit [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] in
private theorem sub_pullback_mem_classCutoffKernel (x a : G) (f : SchwartzBruhat G) :
    pullback (conjugationHomeomorph a) f - f ∈ classCutoffKernel μ x := by
  refine ⟨univ, ⟨isClopen_univ, by simp⟩, mem_univ _, ?_⟩
  intro V hv _ _
  rw [map_sub, sub_eq_zero, density_apply, density_apply]
  let t (y : G) := LocallyConstant.charFn ℂ hv.clopen y * f y
  calc
    _ = ∫ y, t (a * y * a⁻¹) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      change V.indicator (1 : G → ℂ) y * f (a * y * a⁻¹) =
        V.indicator (1 : G → ℂ) (a * y * a⁻¹) * f (a * y * a⁻¹)
      by_cases hy : y ∈ V
      · rw [indicator_of_mem hy, indicator_of_mem ((hv.inv a y).mpr hy)]
        rfl
      · rw [indicator_of_notMem hy, indicator_of_notMem ((hv.inv a y).not.mpr hy)]
    _ = ∫ y, t (y * a⁻¹) ∂μ := integral_mul_left_eq_self (fun z => t (z * a⁻¹)) a
    _ = _ := integral_mul_right_eq_self t a⁻¹

variable [μ.IsOpenPosMeasure]

omit [SigmaCompactSpace G] [IsMulLeftInvariant μ] [IsMulRightInvariant μ] in
private theorem exists_class_cutoff_distribution (x : G) :
    ∃ D : Distribution G, D ∈ (classCutoffKernel μ x).dualAnnihilator ∧ D ≠ 0 := by
  obtain ⟨U, hc, hu, hx, _⟩ := exists_compact_clopen (show (univ : Set G) ∈ nhds x from Filter.univ_mem)
  have hn : characteristic hu hc ∉ classCutoffKernel μ x := by
    rintro ⟨V, hv, hxv, h⟩
    apply RenardHaar.ofMeasure_characteristic_ne_zero μ (hu.inter hv.clopen)
      (hc.inter_right hv.clopen.isClosed) ⟨x, hx, hxv⟩
    have he := h V hv hxv Subset.rfl
    rw [← he, ofMeasure_apply, density_apply]
    apply integral_congr_ae
    filter_upwards with y
    simp only [characteristic_apply, LocallyConstant.coe_charFn]
    by_cases hy : y ∈ V
    · rw [indicator_of_mem hy, Pi.one_apply, one_mul]
      by_cases hu : y ∈ U
      · rw [indicator_of_mem (show y ∈ U ∩ V from ⟨hu, hy⟩), indicator_of_mem hu]
      · rw [indicator_of_notMem (show y ∉ U ∩ V from fun h => hu h.1), indicator_of_notMem hu]
    · rw [indicator_of_notMem (show y ∉ U ∩ V from fun h => hy h.2), indicator_of_notMem hy, zero_mul]
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hn
  push Not at hn
  obtain ⟨D, hd, hn⟩ := hn
  exact ⟨D, hd, fun he => hn (by rw [he]; rfl)⟩

/-- Vanishing on all sufficiently small invariant clopen neighborhoods implies
vanishing under every invariant distribution carried by the class. -/
theorem OnConjugacyClass.eq_zero_of_mem_classCutoffKernel (hR : HasClassSeparation R)
    (hx : x ∈ R) {E : Distribution G} (hE : OnConjugacyClass x E) {f : SchwartzBruhat G}
    (hf : f ∈ classCutoffKernel μ x) : E f = 0 := by
  obtain ⟨D, hd, hn⟩ := exists_class_cutoff_distribution μ x
  have hz := (Submodule.mem_dualAnnihilator D).mp hd
  have hD : OnConjugacyClass x D := by
    refine ⟨(isConjugationInvariant_iff D).mpr ?_, ?_⟩
    · intro a g
      have he := hz _ (sub_pullback_mem_classCutoffKernel μ x a g)
      rwa [map_sub, sub_eq_zero] at he
    · intro g hg
      exact hz _ (mem_classCutoffKernel_of_zero_on_class μ hR hx hg)
  obtain ⟨c, rfl⟩ := hD.exists_smul hn (class_closed hR hx) hE
  rw [LinearMap.smul_apply, hz _ hf, smul_zero]

/-- Integer indicator version, using only clopen unions of classes inside the locus. -/
theorem OnConjugacyClass.eq_zero_of_class_integrals (hR : HasClassSeparation R)
    (hx : x ∈ R) {E : Distribution G} (hE : OnConjugacyClass x E) {f : SchwartzBruhat G}
    (hf : ∀ V, ClassClopen V → V ⊆ R → (∫ y, f y * (↑(V.indicator (1 : G → ℤ) y : ℤ) : ℂ) ∂μ) = 0) :
    E f = 0 := by
  obtain ⟨U, hu, hxu, hsub⟩ := (hR x hx).1
  refine hE.eq_zero_of_mem_classCutoffKernel μ hR hx ⟨U, hu, hxu, ?_⟩
  intro V hv _ hVU
  rw [density_apply, ← hf V hv (hVU.trans hsub)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ V
  · rw [(LocallyConstant.charFn_eq_one ℂ y hv.clopen).mpr hy, indicator_of_mem hy]
    simp
  · rw [(LocallyConstant.charFn_eq_zero ℂ y hv.clopen).mpr hy, indicator_of_notMem hy]
    simp

end Langlands.HarmonicAnalysis.Distribution
