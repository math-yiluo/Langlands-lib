import Langlands.Representation.Archimedean.HarishChandraRegularCharacterNormalization
import Langlands.Representation.Archimedean.HarishChandraRegularHaarDensity

/-! # A representative for the trace distribution on the regular set -/

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.OperatorIdeals MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

omit [I.Boundaryless] in
private theorem eqOn_of_supportedTest_integrals_eq {U : Set G} (hU : IsOpen U)
    {v w : G → ℂ} (hv : ContinuousOn v U) (hw : ContinuousOn w U)
    (h : ∀ f : ManifoldTestFunction I G, tsupport (f : G → ℂ) ⊆ U →
      Integrable (fun y ↦ f.val y * v y) μ ∧ Integrable (fun y ↦ f.val y * w y) μ ∧
        (∫ y, f.val y * v y ∂μ) = ∫ y, f.val y * w y ∂μ) :
    EqOn v w U := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have hae : ∀ᵐ y ∂μ, y ∈ U → (v - w) y = 0 := by
    apply hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((hv.sub hw).locallyIntegrableOn hU.measurableSet)
    intro f hfs hfc hfu
    let fℂ : ManifoldTestFunction I G := ⟨fun y ↦ (f y : ℂ),
      Complex.ofRealCLM.contDiff.contMDiff.comp hfs, hfc.comp_left Complex.ofReal_zero⟩
    obtain ⟨hi, hj, heq⟩ := h fℂ
      ((tsupport_comp_subset Complex.ofReal_zero f).trans hfu)
    simp only [Pi.sub_apply, Complex.real_smul, mul_sub]
    rw [integral_sub hi hj, heq, sub_self]
  exact Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hU.measurableSet).mpr (hae.mono fun _ hy hyU ↦ sub_eq_zero.mp (hy hyU)))
    hU hv hw

/-- A density representing the distribution on tests supported in `U`, with
its values set to zero on the complement. -/
def IsSmoothHaarRepresentativeOn (D : ManifoldTestFunction I G →ₗ[ℂ] ℂ)
    (U : Set G) (Θ : G → ℂ) : Prop :=
  ContMDiffOn I 𝓘(ℝ, ℂ) ∞ Θ U ∧ EqOn Θ 0 Uᶜ ∧
    ∀ f : ManifoldTestFunction I G, tsupport (f : G → ℂ) ⊆ U →
      Integrable (fun y ↦ f.val y * Θ y) μ ∧ D f = ∫ y, f.val y * Θ y ∂μ

omit [I.Boundaryless] in
/-- Compatible smooth local densities give a smooth representative on the
open set and its supported tests. -/
theorem HasSmoothLocalHaarDensityOn.exists_smoothHaarRepresentative
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} {U : Set G}
    (hLocal : HasSmoothLocalHaarDensityOn I D μ U) :
    ∃ Θ : G → ℂ, IsSmoothHaarRepresentativeOn I μ D U Θ := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  choose V hmem hVU θ hθ htest using fun x : U ↦ hLocal x x.property
  have huniq (i j : U) : EqOn (θ i) (θ j) ((V i : Set G) ∩ V j) := by
    apply eqOn_of_supportedTest_integrals_eq I μ ((V i).isOpen.inter (V j).isOpen)
      ((hθ i).continuousOn.mono inter_subset_left) ((hθ j).continuousOn.mono inter_subset_right)
    intro f hf
    obtain ⟨hi, hei⟩ := htest i f (hf.trans inter_subset_left)
    obtain ⟨hj, hej⟩ := htest j f (hf.trans inter_subset_right)
    exact ⟨hi, hj, hei.symm.trans hej⟩
  let Θ (y : G) := if hy : y ∈ U then θ ⟨y, hy⟩ y else 0
  have hΘ (i : U) : EqOn Θ (θ i) (V i) := by
    intro y hy
    let j : U := ⟨y, hVU i hy⟩
    simp only [Θ, dite_eq_left (hVU i hy)]
    exact huniq j i ⟨hmem j, hy⟩
  have hsmooth : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ Θ U := by
    intro y hy
    let i : U := ⟨y, hy⟩
    have hneigh := (V i).isOpen.mem_nhds (hmem i)
    exact (((hθ i).contMDiffAt hneigh).congr_of_eventuallyEq
      ((hΘ i).eventuallyEq_of_mem hneigh)).contMDiffWithinAt
  refine ⟨Θ, hsmooth, fun _ hy ↦ dite_eq_right hy, fun f hf ↦ ?_⟩
  have hCover : tsupport (f : G → ℂ) ⊆ ⋃ i : U, (V i : Set G) := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hf hy⟩, hmem ⟨y, hf hy⟩⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    (isClosed_tsupport (f := (f : G → ℂ))) (fun i ↦ (V i : Set G)) (fun i ↦ (V i).isOpen) hCover
  let t (i : U) : ManifoldTestFunction I G :=
    ⟨fun y ↦ f.val y * (ρ i y : ℂ),
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        (f.contMDiff.prodMk_space (Complex.ofRealCLM.contDiff.contMDiff.comp (ρ i).contMDiff)),
      f.hasCompactSupport.mul_right⟩
  have ht (i : U) : tsupport (t i : G → ℂ) ⊆ V i :=
    tsupport_mul_subset_right.trans ((tsupport_comp_subset Complex.ofReal_zero (ρ i)).trans (hρ i))
  have hpiece (i : U) : Integrable (fun y ↦ (t i).val y * Θ y) μ ∧
      D (t i) = ∫ y, (t i).val y * Θ y ∂μ := by
    have heq : (fun y ↦ (t i).val y * θ i y) = fun y ↦ (t i).val y * Θ y := by
      funext y
      by_cases hy : y ∈ V i
      · rw [hΘ i hy]
      · have hz : (t i).val y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (ht i h))
        rw [hz, zero_mul, zero_mul]
    simpa only [heq] using htest i (t i) (ht i)
  have hfinite := ρ.locallyFinite.finite_nonempty_inter_compact f.hasCompactSupport
  let s := hfinite.toFinset
  have hsum : ∑ i ∈ s, t i = f := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change (∑ i ∈ s, f.val y * (ρ i y : ℂ)) = f.val y
    by_cases hy : y ∈ tsupport (f : G → ℂ)
    · have hsy : ρ.finsupport y ⊆ s := by
        intro i hi
        exact hfinite.mem_toFinset.mpr ⟨y, (ρ.mem_finsupport y).mp hi, hy⟩
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, ρ.sum_finsupport' y hy hsy, Complex.ofReal_one,
        mul_one]
    · have hz : f.val y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hz]
  have hprod : (fun y ↦ ∑ i ∈ s, (t i).val y * Θ y) = fun y ↦ f.val y * Θ y := by
    funext y
    rw [← Finset.sum_mul]
    exact congrArg (· * Θ y) (by
      simpa only [Submodule.coe_sum, Finset.sum_apply] using
        congrArg (fun a : ManifoldTestFunction I G ↦ a.val y) hsum)
  refine ⟨hprod ▸ integrable_finsetSum s (fun i _ ↦ (hpiece i).1), ?_⟩
  calc
    D f = ∑ i ∈ s, D (t i) := by rw [← map_sum, hsum]
    _ = ∑ i ∈ s, ∫ y, (t i).val y * Θ y ∂μ :=
      Finset.sum_congr rfl fun i _ ↦ (hpiece i).2
    _ = ∫ y, ∑ i ∈ s, (t i).val y * Θ y ∂μ :=
      (integral_finsetSum s (fun i _ ↦ (hpiece i).1)).symm
    _ = _ := congrArg (fun a : G → ℂ ↦ ∫ y, a y ∂μ) hprod

/-- If the integrated actions are trace class, the trace character on the
regular locus has a smooth Haar representative with central covariance. -/
theorem IrreducibleUnitaryHilbertRepresentation.exists_regularTraceRepresentative
    (hG : IsHarishChandraClass (G := G) I) {K : Subgroup G}
    (π : IrreducibleUnitaryHilbertRepresentation G K)
    (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f)) :
    ∃ Θ : G → ℂ,
      IsSmoothHaarRepresentativeOn I μ (π.characterTraceLinear I μ hTrace)
        {g | IsHarishChandraRegular I g} Θ ∧
      ∀ (z : Subgroup.center G) (c : ℂ),
        (∀ v : π.Space, π.action z v = c • v) → ∀ g, Θ ((z : G) * g) = c * Θ g := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨Θ, hΘ⟩ := HasSmoothLocalHaarDensityOn.exists_smoothHaarRepresentative I μ
    (π.hasSmoothLocalHaarDensityOn_characterTraceLinear I hG μ hTrace)
  refine ⟨Θ, hΘ, fun z c hz g ↦ ?_⟩
  have hcenter := isHarishChandraRegular_center_mul I z
  by_cases hg : IsHarishChandraRegular I g
  · refine eqOn_of_supportedTest_integrals_eq I μ (isOpen_setOf_isHarishChandraRegular I)
      (hΘ.1.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        (fun x hx ↦ (hcenter x).2 hx)) (continuousOn_const.mul hΘ.1.continuousOn) ?_ hg
    intro f hf
    let fz := leftTranslateManifoldTest I (z : G) f
    have hfz : tsupport (fz : G → ℂ) ⊆ {g | IsHarishChandraRegular I g} := by
      change tsupport ((f : G → ℂ) ∘ fun x ↦ (z : G)⁻¹ * x) ⊆ _
      intro x hx
      have h := (hcenter ((z : G)⁻¹ * x)).2
        (hf (tsupport_comp_subset_preimage (f : G → ℂ)
          (continuous_const.mul continuous_id) hx))
      rwa [mul_inv_cancel_left] at h
    obtain ⟨hi, hχ⟩ := hΘ.2.2 f hf
    obtain ⟨hiz, hχz⟩ := hΘ.2.2 fz hfz
    change operatorTrace (π.integratedAction I μ f) = _ at hχ
    change operatorTrace (π.integratedAction I μ fz) = _ at hχz
    have hπ : π.integratedAction I μ fz = c • π.integratedAction I μ f := by
      rw [IrreducibleUnitaryHilbertRepresentation.integratedAction_leftTranslate
        I π μ (z : G) f]
      ext v
      exact hz _
    change Integrable (fun x ↦ f.val x * Θ ((z : G) * x)) μ ∧
      Integrable (fun x ↦ f.val x * (c * Θ x)) μ ∧
      (∫ x, f.val x * Θ ((z : G) * x) ∂μ) = ∫ x, f.val x * (c * Θ x) ∂μ
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Function.comp_def, fz, leftTranslateManifoldTest_apply, inv_mul_cancel_left]
        using (measurePreserving_mul_left μ (z : G)).integrable_comp_of_integrable hiz
    · simpa only [mul_left_comm c] using hi.const_mul c
    · calc
        _ = ∫ x, (fz : G → ℂ) x * Θ x ∂μ := by
          simpa only [fz, leftTranslateManifoldTest_apply, inv_mul_cancel_left] using
            integral_mul_left_eq_self (μ := μ) (fun x ↦ (fz : G → ℂ) x * Θ x) (z : G)
        _ = operatorTrace (π.integratedAction I μ fz) := hχz.symm
        _ = c * operatorTrace (π.integratedAction I μ f) := by
          rw [hπ, operatorTrace_smul c _ (hTrace f)]
        _ = _ := by
          rw [hχ]
          change c • (∫ x, (f : G → ℂ) x * Θ x ∂μ) = _
          rw [← integral_smul]
          simp only [smul_eq_mul, mul_left_comm]
  · rw [hΘ.2.1 (show (z : G) * g ∈ {x | IsHarishChandraRegular I x}ᶜ from
      fun h ↦ hg ((hcenter g).1 h)), hΘ.2.1 (show g ∈ {x | IsHarishChandraRegular I x}ᶜ from hg)]
    exact (mul_zero c).symm

end Langlands.Archimedean
