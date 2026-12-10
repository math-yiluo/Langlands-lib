import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.ZeroGroupTestFunction
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

/-!
# Regular character functions on `⁰G` for `G` and for the real reductive group `⁰G`

Let `R : RealReductiveGroup 𝔸 G` be of inner type and `R₀ = R.zeroReductive hR` the real
reductive structure on `⁰G`. A Hilbert representation `π` of `G` has regular character
functions in two senses: `Θ : ⁰G → ℂ` for `R`, a character `χ` of `A_G` and a Haar measure `μ`
on `⁰G` (`IsRegularCharacterFunction π χ μ Θ`), and `Θ₀ : ⁰(⁰G) → ℂ` for `R₀`, the restriction
`π|⁰G` and a Haar measure `μ₀` on `⁰(⁰G) = ⁰G`. This module proves that the two agree at every
regular element (`eq_of_isRegularCharacterFunction_zeroReductive`).
-/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- **Local integrability from integrability against bump functions**: on a finite-dimensional
smooth manifold, a function `Ψ` such that `φ Ψ` is integrable for every smooth compactly supported
real `φ` is locally integrable. -/
theorem locallyIntegrable_of_integrable_bump_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] {ν : Measure M} {Ψ : M → ℂ}
    (h : ∀ φ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      Integrable (fun x => (φ x : ℂ) * Ψ x) ν) :
    LocallyIntegrable Ψ ν := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨U, hU, hKU, hUcompact⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨φ, hφ, _, hsupp, hval⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E) (n := ⊤) hU hK.isClosed hKU
  have hφcompact : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    rwa [hsupp]
  refine (h φ hφ hφcompact).integrableOn.congr_fun (fun x hx => ?_) hK.measurableSet
  simp [(hval x).mp hx]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)

/-- **The split Lie component of `⁰G` is trivial**: for `Y` in it, `exp Y` lies in
`⁰(⁰G) = ⁰G`, so `Y = 0`. -/
theorem zeroReductive_lieSplitComponent : (R.zeroReductive hR).lieSplitComponent = ⊥ := by
  rw [eq_bot_iff]
  intro Y hY
  have hmem : (R.zeroReductive hR).exp Y ∈ (R.zeroReductive hR).zeroGroup := by
    rw [R.zeroGroup_zeroReductive hR]
    exact Subgroup.mem_top _
  exact (Submodule.mem_bot ℝ).mpr
    ((R.zeroReductive hR).eq_zero_of_mem_lieSplitComponent_of_exp_mem
      (R.zeroReductive_isInnerType hR) hY hmem)

/-- **Regular character functions for `G` and for `⁰G` agree at regular elements.** Let `Θ` be a
regular character function of `π` for `R`, a continuous character `χ` of `A_G` and a Haar
measure `μ` on `⁰G`, and `Θ₀` one of `π|⁰G` for `R₀ = R.zeroReductive hR`, a character `χ₀` of
the (trivial) split component of `R₀` and a Haar measure `μ₀` on `⁰(⁰G)`. Then `Θ g = Θ₀ g` for
every `g ∈ ⁰G` with `R.IsRegular g`. -/
theorem eq_of_isRegularCharacterFunction_zeroReductive
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    [MeasurableSpace (R.zeroReductive hR).zeroGroup]
    [BorelSpace (R.zeroReductive hR).zeroGroup]
    {π : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {χ₀ : (R.zeroReductive hR).splitComponent →* ℂˣ}
    {μ₀ : Measure (R.zeroReductive hR).zeroGroup} [μ₀.IsHaarMeasure]
    {Θ₀ : (R.zeroReductive hR).zeroGroup → ℂ}
    (hΘ₀ : IsRegularCharacterFunction (π.restrict R.zeroGroup) χ₀ μ₀ Θ₀)
    {g : R.zeroGroup} (hg : R.IsRegular (g : G)) :
    Θ g = Θ₀ ⟨g, R.mem_zeroGroup_zeroReductive hR g⟩ := by
  classical
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := (R.zeroReductive hR).expChartedSpace
  let := (R.zeroReductive hR).lieGroup ∞
  let : T2Space R.zeroGroup := (R.zeroReductive hR).isEmbedding.t2Space
  let : SecondCountableTopology R.zeroGroup :=
    (Units.isOpenEmbedding_val.isEmbedding.comp
      (R.zeroReductive hR).isEmbedding).secondCountableTopology
  let : LocallyCompactSpace R.zeroGroup :=
    ChartedSpace.locallyCompactSpace (R.zeroReductive hR).lieAlgebra R.zeroGroup
  have h₀ := R.zeroGroup_zeroReductive hR
  have hs := R.zeroReductive_lieSplitComponent hR
  let e := (R.zeroReductive hR).fullSliceEquiv h₀
  have he : (⇑e : (R.zeroReductive hR).zeroGroup → R.zeroGroup) = Subtype.val := rfl
  let m : Measure R.zeroGroup := μ₀.map e
  have : m.IsHaarMeasure := e.isHaarMeasure_map μ₀
  let c : ℝ≥0 := Measure.haarScalarFactor m μ
  have hm : m = c • μ := Measure.isMulLeftInvariant_eq_smul m μ
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure m μ
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hsymm : ∀ x : (R.zeroReductive hR).zeroGroup, e.symm (x : R.zeroGroup) = x :=
    fun x => e.symm_apply_apply x
  let D : R.zeroGroup → ℂ := fun x => Θ₀ (e.symm x)
  -- test functions on `⁰G` for the exponential charts of `R₀`
  have hT0 : ∀ f : R.zeroGroup → ℂ,
      ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞ f → HasCompactSupport f →
        f ∈ TestFunction (R.zeroReductive hR) χ₀ := fun f hfs hfc =>
    ((R.zeroReductive hR).mem_testFunction_of_fullSlice h₀ hs).mpr ⟨hfs, hfc⟩
  have hT1 : ∀ f : R.zeroGroup → ℂ,
      ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞ f → HasCompactSupport f →
        f ∈ TestFunction (R.zeroReductive hR) 1 := fun f hfs hfc =>
    ((R.zeroReductive hR).mem_testFunction_of_fullSlice h₀ hs).mpr ⟨hfs, hfc⟩
  have hext : ∀ f : R.zeroGroup → ℂ, ∀ x : R.zeroGroup,
      R.extendTestFunction hR χ f (x : G) = f x := fun f x =>
    congrFun (R.extendTestFunction_restrict hR χ f) x
  -- integrals against `D` for `μ₀`, `m` and `μ`
  have hint : ∀ f : R.zeroGroup → ℂ,
      ∫ x, f x * D x ∂m = ∫ x₀, f x₀ * Θ₀ x₀ ∂μ₀ := fun f => by
    rw [hme.integral_map]
    rfl
  -- the two distributions agree
  have htest : ∀ f : R.zeroGroup → ℂ,
      ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞ f → HasCompactSupport f →
        ∫ x, f x * Θ x ∂μ = ∫ x, f x * D x ∂μ := by
    intro f hfs hfc
    have hF := R.extendTestFunction_mem_testFunction hR χ hχ (hT1 f hfs hfc)
    obtain ⟨T, hT, htr, hI⟩ := hΘ.2.2 _ hF
    have h0 := hΘ₀.2.2 f (hT0 f hfs hfc)
    rw [← R.extendTestFunction_restrict hR χ f] at h0
    obtain ⟨T₀, -, htr₀, hI₀⟩ := (R.hasTraceOn_restrict_iff hR π μ₀ _ _).mpr h0
    have hTT : T₀ = ((c : ℝ) : ℂ) • T := by
      ext v
      rw [(hI₀ v).2, smul_apply, (hI v).2, ← he]
      change ∫ x, R.extendTestFunction hR χ f (x : G) • π.action (x : G) v ∂m = _
      rw [hm, integral_smul_nnreal_measure, NNReal.smul_def, Complex.coe_smul]
    have key : ((c : ℝ) : ℂ) * ∫ x, f x * Θ x ∂μ = ((c : ℝ) : ℂ) * ∫ x, f x * D x ∂μ := by
      calc ((c : ℝ) : ℂ) * ∫ x, f x * Θ x ∂μ
          = ((c : ℝ) : ℂ) * operatorTrace T := by
            rw [htr]
            simp only [hext]
        _ = operatorTrace T₀ := by rw [hTT, operatorTrace_smul _ T hT]
        _ = ∫ x₀, f x₀ * Θ₀ x₀ ∂μ₀ := by
            rw [htr₀]
            simp only [hext]
        _ = ∫ x, f x * D x ∂m := (hint f).symm
        _ = ((c : ℝ) : ℂ) * ∫ x, f x * D x ∂μ := by
            rw [hm, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    exact mul_left_cancel₀ (by exact_mod_cast hc.ne') key
  -- local integrability
  have hΘloc : LocallyIntegrable Θ μ := by
    refine locallyIntegrable_of_integrable_bump_mul (E := (R.zeroReductive hR).lieAlgebra)
      fun φ hφ hφc => ?_
    have hfs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.contMDiff.comp hφ
    have hfc : HasCompactSupport (fun x => (φ x : ℂ)) := hφc.comp_left Complex.ofReal_zero
    have hF := R.extendTestFunction_mem_testFunction hR χ hχ (hT1 _ hfs hfc)
    have hi := hΘ.2.1 _ hF
    simp only [hext] at hi
    exact hi
  have hDloc : LocallyIntegrable D μ := by
    refine locallyIntegrable_of_integrable_bump_mul (E := (R.zeroReductive hR).lieAlgebra)
      fun φ hφ hφc => ?_
    have hfs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.contMDiff.comp hφ
    have hfc : HasCompactSupport (fun x => (φ x : ℂ)) := hφc.comp_left Complex.ofReal_zero
    have hi := hΘ₀.2.1 _ (hT0 _ hfs hfc)
    have hm' : Integrable (fun x => (φ x : ℂ) * D x) m := by
      refine hme.integrable_map_iff.mpr ?_
      simpa only [D, Function.comp_def, he, hsymm] using hi
    rw [hm] at hm'
    exact (integrable_smul_measure (c := (c : ℝ≥0∞)) hc' ENNReal.coe_ne_top).mp hm'
  -- conclusion on the open set of regular elements
  have hae : Θ =ᵐ[μ] D := by
    apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) hΘloc hDloc
    intro φ hφ hφc
    have hfs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.contMDiff.comp hφ
    have hfc : HasCompactSupport (fun x => (φ x : ℂ)) := hφc.comp_left Complex.ofReal_zero
    simpa only [Complex.real_smul] using htest _ hfs hfc
  let U : Set R.zeroGroup := {x | R.IsRegular (x : G)}
  have hU : IsOpen U := R.isOpen_regularSet.preimage (continuous_subtype_val)
  have hΘc : ContinuousOn Θ U := hΘ.1
  have hDc : ContinuousOn D U := by
    refine hΘ₀.1.comp e.symm.continuous.continuousOn fun x hx => ?_
    change (R.zeroReductive hR).IsRegular (x : R.zeroGroup)
    exact (R.isRegular_zeroReductive_iff hR x).mpr hx
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hU hΘc hDc hg

end Langlands.RealReductive.RealReductiveGroup
