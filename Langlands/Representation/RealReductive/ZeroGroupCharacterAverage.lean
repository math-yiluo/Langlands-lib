import Langlands.Analysis.OperatorTraceIsometry
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentConstituent
import Langlands.Representation.RealReductive.IdentityComponentRegularCharacterTransferProof
import Langlands.Representation.RealReductive.SubgroupRegularCharacterAverage
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

/-! # Character comparison on the identity component of the zero group -/

noncomputable section

set_option autoImplicit false

open Function MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸

/-- A smooth compactly supported test restricts to the identity component with
its exponential charts. -/
def identityComponentManifoldTest
    (f : letI := R.expChartedSpace; ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
    letI := R.identityComponent.expChartedSpace
    ManifoldTestFunction 𝓘(ℝ, R.identityComponent.lieAlgebra)
      (Subgroup.connectedComponentOfOne G) := by
  let := R.expChartedSpace
  let := R.identityComponent.expChartedSpace
  refine ⟨fun h => (f : G → ℂ) h, ?_, ?_⟩
  · intro h
    rw [R.identityComponent.contMDiffAt_iff_contDiffAt_mul_exp]
    have hf := (R.contMDiffAt_iff_contDiffAt_mul_exp).mp (f.contMDiff (h : G))
    have he : ContDiff ℝ ∞ R.identityComponentLieEquiv :=
      R.identityComponentLieEquiv.toLinearMap.toContinuousLinearMap.contDiff
    have hc := ContDiffAt.comp (0 : R.identityComponent.lieAlgebra)
      (by simpa only [map_zero] using hf) he.contDiffAt
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
    simp only [comp_apply, Subgroup.coe_mul, R.coe_identityComponent_exp]
  · exact f.hasCompactSupport.comp_isClosedEmbedding
      isClosed_connectedComponent.isClosedEmbedding_subtypeVal

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup

/-- Along the identity component of the zero group, the finite sum of the
conjugates of the constituent character is a nonzero multiple of the
regular character of the ambient representation. -/
theorem exists_identityComponent_sum_character_eq_smul
    (hI : R.IsInnerType)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {δ : HilbertRepresentation.{v, w} G} {τ : HilbertRepresentation.{v, w} H}
    (hIrr : (δ.restrict R.zeroGroup).IsIrreducible)
    (hU : (δ.restrict R.zeroGroup).IsUnitary)
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    {Φ : (R.zeroReductive hI).identityComponent.zeroGroup → ℂ}
    (hΦ : let S := (R.zeroReductive hI).identityComponent
      IsRegularCharacterFunction τ (1 : S.splitComponent →* ℂˣ)
        ((R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype) Φ)
    (C : Submodule ℂ δ.Space) (hClosed : IsClosed (C : Set δ.Space)) (hCne : C ≠ ⊥)
    (hC : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    (e : C ≃ₗᵢ[ℂ] τ.Space)
    (he : ∀ (h : H) (x : C),
      e ⟨(δ.restrict R.zeroGroup).action (h : R.zeroGroup) (x : δ.Space),
        hC h h.property x x.property⟩ = τ.action h (e x)) :
    letI : Subgroup.Normal H := (compactCartanIdentityComponent (R.zeroReductive hI)).1
    let S := (R.zeroReductive hI).identityComponent
    let i := (S.fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)).symm
    ∃ c : ℂ, 1 ≤ c.re ∧
      ∀ (r : R.zeroGroup ⧸ H → R.zeroGroup), (∀ q, QuotientGroup.mk (r q) = q) →
        ∀ h : H, R.IsRegular ((h : R.zeroGroup) : G) →
          (∑ᶠ q, Φ (i ((normalSubgroupConjugation H (r q)).symm h))) = c * Θ h := by
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let htop := R.zeroGroup_identityComponent_zeroReductive hI
  let j := S.fullSliceEquiv htop
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let ν := μH.comap S.zeroGroup.subtype
  change IsRegularCharacterFunction τ (1 : S.splitComponent →* ℂˣ) ν Φ at hΦ
  let J := 𝓘(ℝ, R₀.lieAlgebra)
  let := R₀.expChartedSpace
  let := R₀.identityComponent.expChartedSpace
  let := R₀.lieGroup ∞
  let : T2Space R.zeroGroup := R₀.isEmbedding.t2Space
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace R.zeroGroup := ChartedSpace.locallyCompactSpace R₀.lieAlgebra R.zeroGroup
  let : Subgroup.Normal H := (compactCartanIdentityComponent R₀).1
  let : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent R₀).2.2.1
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hI μ
  let : CompleteSpace (↥C) := by
    have := hClosed
    exact IsClosed.completeSpace_coe
  let ρ : R.zeroGroup →* (δ.Space →L[ℂ] δ.Space) := (δ.restrict R.zeroGroup).action
  let σ : H →* (C →L[ℂ] C) := ((δ.restrict R.zeroGroup).subrepresentation H C hClosed hC).action
  have hσ (h : H) (x : C) : ρ (h : R.zeroGroup) (x : δ.Space) = C.subtype (σ h x) := rfl
  have heσ (h : H) (x : C) : e (σ h x) = τ.action h (e x) := he h x
  let reg := R₀.regularSet
  let Ψ (h : H) := Φ (j.symm h)
  have hΨc : ContinuousOn Ψ (Subtype.val ⁻¹' reg) := by
    refine hΦ.1.comp j.symm.continuous.continuousOn fun h hh => ?_
    exact (R₀.isRegular_identityComponent_iff h).mpr hh
  have hΘc : ContinuousOn Θ reg :=
    hΘ.1.mono fun g hg => (R.isRegular_zeroReductive_iff hI g).mp hg
  have hΘt (f : ManifoldTestFunction J R.zeroGroup) :
      Integrable (fun g : R.zeroGroup => (f : R.zeroGroup → ℂ) g * Θ g) μ ∧
      ∃ T : δ.Space →L[ℂ] δ.Space, IsTraceClass T ∧
        operatorTrace T = (∫ g, (f : R.zeroGroup → ℂ) g * Θ g ∂μ) ∧
        ∀ x : δ.Space,
          Integrable (fun g : R.zeroGroup => (f : R.zeroGroup → ℂ) g •
            δ.action (g : G) x) μ ∧
          T x = ∫ g : R.zeroGroup, (f : R.zeroGroup → ℂ) g • δ.action (g : G) x ∂μ := by
    have hf : (f : R.zeroGroup → ℂ) ∈ TestFunction R₀ 1 :=
      (R₀.mem_testFunction_of_fullSlice (R.zeroGroup_zeroReductive hI)
        (R.zeroReductive_lieSplitComponent hI)).mpr ⟨f.contMDiff, f.hasCompactSupport⟩
    let F := R.extendTestFunction hI χ (f : R.zeroGroup → ℂ)
    have hF : F ∈ TestFunction R χ := R.extendTestFunction_mem_testFunction hI χ hχ hf
    have hEq : (fun g : R.zeroGroup => F g) = (f : R.zeroGroup → ℂ) :=
      R.extendTestFunction_restrict hI χ _
    constructor
    · simpa only [← hEq] using hΘ.2.1 F hF
    · obtain ⟨T, hTc, hTtr, hTint⟩ := hΘ.2.2 F hF
      refine ⟨T, hTc, ?_, fun x => ?_⟩
      · simpa only [congrFun hEq] using hTtr
      · exact ⟨by simpa only [congrFun hEq] using (hTint x).1,
          by simpa only [congrFun hEq] using (hTint x).2⟩
  have hj : MeasurableEmbedding j := j.toHomeomorph.measurableEmbedding
  have hm : Measure.map j ν = μH := by
    change Measure.map j (μH.comap j) = μH
    rw [hj.map_comap, j.surjective.range_eq, Measure.restrict_univ]
  have hsplit : S.lieSplitComponent = ⊥ := by
    refine eq_bot_iff.mpr fun Y hY => (Submodule.mem_bot ℝ).mpr ?_
    exact S.eq_zero_of_mem_lieSplitComponent_of_exp_mem
      (Bridge.isInnerType_identityComponent R₀ (R.zeroReductive_isInnerType hI))
      hY (htop ▸ Subgroup.mem_top _)
  have hΨt : IsSubgroupManifoldTraceFunction J H μH σ Ψ := by
    intro f
    let fH := R₀.identityComponentManifoldTest f
    have htest : (fH : H → ℂ) ∈ TestFunction S 1 :=
      (S.mem_testFunction_of_fullSlice htop hsplit).mpr ⟨fH.contMDiff, fH.hasCompactSupport⟩
    obtain ⟨T, hTc, hTtr, hTint⟩ := hΦ.2.2 (fH : H → ℂ) htest
    have htr := hj.integral_map (μ := ν) (fun h : H => (f : R.zeroGroup → ℂ) h * Ψ h)
    rw [hm] at htr
    constructor
    · rw [← hm]
      apply (hj.integrable_map_iff (g := fun h : H => (f : R.zeroGroup → ℂ) h * Ψ h)).mpr
      change Integrable (fun h : S.zeroGroup => (fH : H → ℂ) h * Φ (j.symm (j h))) ν
      simpa only [j.symm_apply_apply] using hΦ.2.1 (fH : H → ℂ) htest
    · refine ⟨isometryConj e.symm T, isTraceClass_isometryConj e.symm T hTc, ?_, fun x => ?_⟩
      · rw [operatorTrace_isometryConj e.symm T hTc, hTtr, htr]
        simp only [Ψ, j.symm_apply_apply]
        rfl
      · have hint := hj.integral_map (μ := ν)
          (fun h : H => (f : R.zeroGroup → ℂ) h • τ.action h (e x))
        rw [hm] at hint
        have hTx : T (e x) = ∫ h : H, (f : R.zeroGroup → ℂ) h • τ.action h (e x) ∂μH :=
          (hTint (e x)).2.trans hint.symm
        calc
          isometryConj e.symm T x = e.symm (T (e x)) := by
            simpa only [e.symm_apply_apply] using isometryConj_apply e.symm T (e x)
          _ = e.symm (∫ h : H, (f : R.zeroGroup → ℂ) h • τ.action h (e x) ∂μH) :=
            congrArg e.symm hTx
          _ = ∫ h : H, e.symm ((f : R.zeroGroup → ℂ) h • τ.action h (e x)) ∂μH :=
            (e.symm.toContinuousLinearEquiv.integral_comp_comm _).symm
          _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun h => by
            change e.symm ((f : R.zeroGroup → ℂ) h • τ.action h (e x)) =
              (f : R.zeroGroup → ℂ) h • σ h x
            rw [map_smul, ← heσ, e.symm_apply_apply])
  obtain ⟨c, hc, hAvg⟩ := exists_sum_conjugates_eq_smul_of_manifoldTrace J H
    R₀.isOpen_connectedComponentOfOne μ ρ hU hIrr
    C hC hCne σ hσ R₀.isOpen_regularSet
    (fun g x hx => (R₀.isRegular_conjugate_iff g x).mpr hx)
    hΨc hΘc hΨt hΘt
  exact ⟨c, hc, fun r hr h hh => hAvg r hr h ((R.isRegular_zeroReductive_iff hI h).mpr hh)⟩

end Langlands.RealReductive.RealReductiveGroup
