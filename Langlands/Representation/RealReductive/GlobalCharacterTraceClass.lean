import Langlands.Representation.RealReductive.GlobalCharacterStatement
import Langlands.Representation.RealReductive.ZeroReductive
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Representation.RealReductive.InductionRepresentation
import Langlands.Representation.Archimedean.CompactIntegratedHilbertSchmidt
import Langlands.Representation.Archimedean.CompactAveragedIntegration
import Langlands.Representation.Archimedean.DixmierMalliavin
import Langlands.Analysis.HilbertSchmidtIdealProof
import Langlands.Analysis.HilbertSchmidtProductTraceClassProof
import Langlands.Analysis.TraceClassIdealProof

noncomputable section

open Function MeasureTheory Set Filter Topology
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.LinearLieGroup
open scoped CompactlySupported ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Regard a smooth compactly supported test as a continuous compactly supported weight. -/
def globalTestWeight : GlobalTestFunction R →ₗ[ℂ] C_c(G, ℂ) where
  toFun f := by
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    have hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f.val := f.property.1
    exact ⟨⟨f.val, hf.continuous⟩, f.property.2⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

@[simp] theorem globalTestWeight_apply (f : GlobalTestFunction R) (g : G) :
    globalTestWeight R f g = f.val g := rfl

private theorem contMDiff_from_realization
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p : M → G} :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (fun x => ((R.toUnits (p x) : 𝔸ˣ) : 𝔸)) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R.lieAlgebra) ∞ p := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := R.expChartedSpace
  let := R.rangeChartedSpace
  intro hp x
  have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, R.lieAlgebra) ∞ (R.rangeEquiv ∘ p) x :=
    R.isExpLieAlgebra.contMDiffAt_of_val (hp x)
  have heq : R.rangeEquiv.symm ∘ R.rangeEquiv ∘ p = p :=
    funext fun y => R.rangeEquiv.symm_apply_apply (p y)
  simpa only [heq] using
    (R.contMDiff_rangeEquiv_and_symm ∞).2.contMDiffAt.comp x h

/-- Dixmier–Malliavin factorization gives trace class for smooth tests when
their integrated actions are Hilbert–Schmidt. -/
theorem isTraceClass_of_integrated_smooth_hilbertSchmidt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hπ : IsContinuousRepresentation π)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hHS : ∀ f : GlobalTestFunction R,
      IsHilbertSchmidt (integratedCompactSupportAction π hπ μ (globalTestWeight R f)))
    (f : GlobalTestFunction R) :
    IsTraceClass (integratedCompactSupportAction π hπ μ (globalTestWeight R f)) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  have hreal : IsClosedLinearRealization 𝓘(ℝ, R.lieAlgebra) R.toUnits :=
    ⟨R.isClosedEmbedding, Bridge.contMDiff_coe_toUnits R, fun _ hp =>
      contMDiff_from_realization R hp.contMDiff⟩
  have hf : f.val ∈ smoothCompactKernels R.lieAlgebra G := f.property
  obtain ⟨n, φ, ψ, _, hfac⟩ :=
    exists_eq_sum_gardingKernelConvolution hreal μ (U := univ) univ_mem ⟨f.val, hf⟩
  let w (a : smoothCompactKernels R.lieAlgebra G) : GlobalTestFunction R :=
    ⟨a.val, a.property⟩
  let T := (integratedCompactSupportAction π hπ μ).comp (globalTestWeight R)
  have hsum : f = ∑ i, w (gardingKernelConvolution μ (φ i) (ψ i)) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, w] using congrArg Subtype.val hfac
  change IsTraceClass (T f)
  rw [hsum, map_sum]
  refine Finset.induction_on Finset.univ (by simpa using isTraceClass_zero) ?_
  intro i s hi hs
  rw [Finset.sum_insert hi]
  apply isTraceClass_add _ _ ?_ hs
  change IsTraceClass (integratedCompactSupportAction π hπ μ
    (globalTestWeight R (w (gardingKernelConvolution μ (φ i) (ψ i)))))
  rw [integratedCompactSupportAction_convolution π hπ μ
    (globalTestWeight R (w (φ i))) (globalTestWeight R (w (ψ i))) _ (fun x => rfl)]
  exact hilbertSchmidtProductTraceClass H H _ _ (hHS (w (ψ i))) (hHS (w (φ i)))

/-- Trace class for smooth tests follows from the Hilbert–Schmidt bound for
all continuous compactly supported weights. -/
theorem isTraceClass_of_integrated_hilbertSchmidt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hπ : IsContinuousRepresentation π)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hHS : ∀ f, IsHilbertSchmidt (integratedCompactSupportAction π hπ μ f))
    (f : GlobalTestFunction R) :
    IsTraceClass (integratedCompactSupportAction π hπ μ (globalTestWeight R f)) :=
  isTraceClass_of_integrated_smooth_hilbertSchmidt R π hπ μ (fun a => hHS (globalTestWeight R a)) f

private theorem isHilbertSchmidt_of_compact_types (π : HilbertRepresentation G)
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
    (q : J →* G) (hq : Continuous q) (j : R.maximalCompact →* J) (hj : Continuous j)
    (hqj : q.comp j = R.maximalCompact.subtype)
    (μ : Measure J) [μ.IsHaarMeasure] [SigmaFinite μ]
    (f : C_c(J, ℂ)) :
    IsHilbertSchmidt (integratedCompactSupportAction (π.action.comp q)
      (π.continuous_action.comp ((hq.comp continuous_fst).prodMk continuous_snd)) μ f) := by
  let K := R.maximalCompact
  let : CompactSpace K := R.compactSpace_maximalCompact
  let : MeasurableSpace K := R.maximalCompactMeasurableSpace
  let : BorelSpace K := R.maximalCompactBorelSpace
  have hπK : IsContinuousRepresentation (π.action.comp K.subtype) :=
    π.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨W, hW, e, he⟩ := exists_equiv_isometric_compactAction _ hπK
  let : CompleteSpace W := hW.completeSpace_coe
  let σ := e.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom.comp π.action
  have hσ : IsContinuousRepresentation σ :=
    e.continuous.comp (π.continuous_action.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  have hσK : IsContinuousRepresentation (σ.comp K.subtype) :=
    hσ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hρ (k : K) (x : W) : ‖σ k x‖ = ‖x‖ := by
    change ‖e (π.action (k : G) (e.symm x))‖ = ‖x‖
    simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, e.apply_symm_apply] using
      he k (e.symm x)
  obtain ⟨ι, b, hb⟩ :=
    exists_hilbertBasis_compactIntegration_bound π.action K e hσK hρ hC
  have hσq : IsContinuousRepresentation (σ.comp q) :=
    hσ.comp ((hq.comp continuous_fst).prodMk continuous_snd)
  have hσqj : IsContinuousRepresentation ((σ.comp q).comp j) :=
    hσq.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  have hsq (w : C_c(K, ℂ)) (s : Finset ι) :
      ∑ i ∈ s, ‖integratedCompactSupportAction ((σ.comp q).comp j)
        hσqj (compactProbabilityHaar K) w (b i)‖ ^ 2 ≤
        max C 0 * ∫ k, ‖w k‖ ^ 2 ∂compactProbabilityHaar K := by
    have hcomp : (σ.comp q).comp j = σ.comp K.subtype := by
      rw [MonoidHom.comp_assoc, hqj]
    simp only [hcomp]
    exact hb w s
  let T := integratedCompactSupportAction (σ.comp q) hσq μ f
  have hT : IsHilbertSchmidt T :=
    isHilbertSchmidt_integratedCompactSupportAction_of_compact_bound
      (σ.comp q) hσq j hj hσqj μ b (le_max_right _ _) hsq f
  have heq : integratedCompactSupportAction (π.action.comp q)
      (π.continuous_action.comp ((hq.comp continuous_fst).prodMk continuous_snd)) μ f =
      e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap) := by
    ext1 x
    change (∫ g, f g • π.action (q g) x ∂μ) =
      e.symm (∫ g, f g • e (π.action (q g) (e.symm (e x))) ∂μ)
    rw [← e.symm.integral_comp_comm]
    simp only [e.symm_apply_apply, map_smul]
  rw [heq]
  exact isHilbertSchmidt_postcomp _ _ (isHilbertSchmidt_precomp _ _ hT)

/-- The integrated operator of a smooth compactly supported test is trace class
under the compact-type multiplicity bound. -/
theorem isTraceClass_integrated_globalTest (π : HilbertRepresentation G)
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (f : GlobalTestFunction R) :
    IsTraceClass (integratedCompactSupportAction π.action π.continuous_action μ (globalTestWeight R f)) := by
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  apply isTraceClass_of_integrated_hilbertSchmidt R π.action π.continuous_action μ _ f
  exact isHilbertSchmidt_of_compact_types R π hC (MonoidHom.id G) continuous_id
    R.maximalCompact.subtype continuous_subtype_val rfl μ

/-- The integrated operator on the zero group is trace class for every covariant
test under the same ambient compact-type multiplicity bound. -/
theorem isTraceClass_integrated_sliceTest (hR : R.IsInnerType) (π : HilbertRepresentation G)
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ) :
    IsTraceClass (integratedOperator π μ f) := by
  let R₀ := R.zeroReductive hR
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R₀.expChartedSpace
  let := R₀.secondCountableTopology
  let := R₀.locallyCompactSpace
  have hinc : ContMDiff 𝓘(ℝ, R₀.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞
      (Subtype.val : R.zeroGroup → G) :=
    contMDiff_from_realization R (Bridge.contMDiff_coe_toUnits R₀)
  obtain ⟨hf, hfc, _⟩ := (mem_testFunction R).mp f.property
  let f₀ : GlobalTestFunction R₀ := ⟨f.val ∘ Subtype.val, hf.comp hinc, hfc⟩
  let q := R.zeroGroup.subtype
  let j := Subgroup.inclusion R.maximalCompact_le_zeroGroup
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hπ₀ : IsContinuousRepresentation (π.action.comp q) :=
    π.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hHS := isHilbertSchmidt_of_compact_types R π hC q continuous_subtype_val j hj rfl μ
  have ht := isTraceClass_of_integrated_hilbertSchmidt R₀ _ hπ₀ μ hHS f₀
  have heq : integratedOperator π μ f =
      integratedCompactSupportAction (π.action.comp q) hπ₀ μ (globalTestWeight R₀ f₀) :=
    ContinuousLinearMap.ext fun _ => rfl
  exact heq ▸ ht

end Langlands.RealReductive
