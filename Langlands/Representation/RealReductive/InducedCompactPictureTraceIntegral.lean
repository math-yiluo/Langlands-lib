import Langlands.Representation.RealReductive.InducedCompactPictureTrace

/-! # The compact-picture trace in Levi and nilradical coordinates -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Analysis.OperatorIdeals Topology
open scoped CompactlySupported InnerProductSpace NNReal Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private def diagonalKernelIntegrand (f : C_c(R.zeroGroup, ℂ))
    (p : R.maximalCompact × (P.leviSlice × P.nilradicalSubgroup)) : δ.Space →L[ℂ] δ.Space :=
  let k := (R.maximalCompactZeroGroupEquiv p.1 : R.zeroGroup)
  f (k * (P.inducingSliceHomeomorph p.2 : R.zeroGroup) * k⁻¹) •
    P.inducingRep δ ν (P.inducingSubgroupCoordinate p.2)

/-- The pointwise trace of the diagonal integrand in compact, Levi, and nilradical
coordinates. -/
def inducedCompactPictureTraceIntegrand (f : C_c(R.zeroGroup, ℂ))
    (p : R.maximalCompact × (P.leviSlice × P.nilradicalSubgroup)) : ℂ :=
  operatorTrace (P.diagonalKernelIntegrand δ ν f p)

variable [FiniteDimensional ℂ δ.Space]

/-- In Levi and nilradical coordinates the trace factor is independent of the nilradical
variable. Only the test function depends on it. -/
theorem inducedCompactPictureTraceIntegrand_apply (f : C_c(R.zeroGroup, ℂ))
    (k : R.maximalCompact) (z : P.leviSlice) (n : P.nilradicalSubgroup) :
    P.inducedCompactPictureTraceIntegrand δ ν f (k, z, n) =
      let a := (R.maximalCompactZeroGroupEquiv k : R.zeroGroup)
      let z' : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
      f (a * ((z : R.zeroGroup) * ⟨n, P.nilradicalSubgroup_le_zeroGroup n.property⟩) * a⁻¹) *
        Complex.exp (ν (P.splitCoord z') + (P.rho (P.splitCoord z') : ℂ)) *
        operatorTrace (δ.action (P.zeroLeviPart z')) := by
  let z' : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
  have hz : P.inducingLevi (P.inducingSubgroupCoordinate (z, n)) = z' :=
    Subtype.ext (P.inducingLevi_eq z.property n.property
      (P.coe_inducingSubgroupCoordinate (z, n)).symm)
  dsimp only [inducedCompactPictureTraceIntegrand, diagonalKernelIntegrand]
  rw [P.inducingRep_apply, hz, smul_smul,
    operatorTrace_smul _ _ (isTraceClass_of_finiteDimensional _)]
  rfl

private def fibreTrace : (δ.Space →L[ℂ] δ.Space) →L[ℂ] ℂ :=
  ∑ i, (innerSL ℂ (stdOrthonormalBasis ℂ δ.Space i)).comp
    (ContinuousLinearMap.apply ℂ δ.Space (stdOrthonormalBasis ℂ δ.Space i))

private theorem fibreTrace_apply (A : δ.Space →L[ℂ] δ.Space) :
    P.fibreTrace δ A = operatorTrace A := by
  let e := ContinuousLinearMap.apply ℂ ℂ A
  unfold fibreTrace
  change e (∑ i, _) = _
  rw [_root_.map_sum, operatorTrace_eq_sum_diagonal (stdOrthonormalBasis ℂ δ.Space)]
  rfl

private theorem continuous_diagonalKernelIntegrand (f : C_c(R.zeroGroup, ℂ)) :
    Continuous (P.diagonalKernelIntegrand δ ν f) := by
  let e (k : R.maximalCompact) := (R.maximalCompactZeroGroupEquiv k : R.zeroGroup)
  let q (x : P.leviSlice × P.nilradicalSubgroup) := (P.inducingSliceHomeomorph x : R.zeroGroup)
  have he : Continuous e :=
    continuous_subtype_val.comp R.maximalCompactZeroGroupEquiv.continuous
  have hq : Continuous q := continuous_subtype_val.comp P.inducingSliceHomeomorph.continuous
  have hsub : Continuous P.inducingSubgroupCoordinate :=
    (continuous_subtype_val.comp hq).subtype_mk _
  have hρ : Continuous (P.inducingRep δ ν ∘ P.inducingSubgroupCoordinate) := by
    apply continuous_clm_apply.mpr
    intro a
    have h := (P.continuous_inducingRep_apply δ ν).comp (hsub.prodMk (continuous_const (y := a)))
    exact h
  change Continuous (fun p : R.maximalCompact × (P.leviSlice × P.nilradicalSubgroup) =>
    f (e p.1 * q p.2 * (e p.1)⁻¹) • (P.inducingRep δ ν ∘ P.inducingSubgroupCoordinate) p.2)
  exact (f.continuous.comp (((he.comp continuous_fst).mul (hq.comp continuous_snd)).mul
    (he.comp continuous_fst).inv)).smul (hρ.comp continuous_snd)

omit [FiniteDimensional ℂ δ.Space] in
private theorem exists_isCompact_diagonalKernelSupport (f : C_c(R.zeroGroup, ℂ)) :
    ∃ S : Set (P.leviSlice × P.nilradicalSubgroup), IsCompact S ∧
      ∀ x ∉ S, ∀ k, P.diagonalKernelIntegrand δ ν f (k, x) = 0 := by
  let e (k : R.maximalCompact) := (R.maximalCompactZeroGroupEquiv k : R.zeroGroup)
  let q (x : P.leviSlice × P.nilradicalSubgroup) := (P.inducingSliceHomeomorph x : R.zeroGroup)
  have hK : IsCompact (Set.range e) :=
    isCompact_range (continuous_subtype_val.comp R.maximalCompactZeroGroupEquiv.continuous)
  have hq : IsClosedEmbedding q :=
    P.isClosed_inducingSlice.isClosedEmbedding_subtypeVal.comp
      P.inducingSliceHomeomorph.isClosedEmbedding
  refine ⟨q ⁻¹' (Set.range e * tsupport f * Set.range e),
    hq.isCompact_preimage ((hK.mul f.hasCompactSupport).mul hK), ?_⟩
  intro x hx k
  have hz : f (e k * q x * (e k)⁻¹) = 0 := by
    by_contra hn
    apply hx
    change q x ∈ Set.range e * tsupport f * Set.range e
    have he : e k⁻¹ = (e k)⁻¹ :=
      congrArg Subtype.val (map_inv R.maximalCompactZeroGroupEquiv k)
    rw [show q x = e k⁻¹ * (e k * q x * (e k)⁻¹) * e k by rw [he]; group]
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨k⁻¹, rfl⟩ (subset_tsupport f hn)) ⟨k, rfl⟩
  change f (e k * q x * (e k)⁻¹) • _ = 0
  rw [hz, zero_smul]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μL : Measure P.leviSlice) [IsHaarMeasure μL]
  (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]

/-- The diagonal trace integrand is absolutely integrable on the product of the
compact, Levi, and nilradical measures. -/
theorem integrable_inducedCompactPictureTraceIntegrand (f : C_c(R.zeroGroup, ℂ)) :
    Integrable (P.inducedCompactPictureTraceIntegrand δ ν f)
      (R.maximalCompactHaar.prod (μL.prod μN)) := by
  let := R.secondCountableTopology_zeroGroup
  let := R.secondCountableTopology
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let I := P.diagonalKernelIntegrand δ ν f
  obtain ⟨S, hS, h0⟩ := P.exists_isCompact_diagonalKernelSupport δ ν f
  have hsupport : HasCompactSupport I :=
    HasCompactSupport.intro (isCompact_univ.prod hS) (fun p hp => h0 p.2 (by simpa using hp) p.1)
  have hi := (P.continuous_diagonalKernelIntegrand δ ν f).integrable_of_hasCompactSupport
    hsupport (μ := R.maximalCompactHaar.prod (μL.prod μN))
  change Integrable (fun p => operatorTrace (I p)) (R.maximalCompactHaar.prod (μL.prod μN))
  simpa only [Function.comp_def, fibreTrace_apply] using
    (P.fibreTrace δ).integrable_comp hi

/-- The diagonal fibre trace is the iterated Levi and nilradical integral of the
pointwise trace integrand. -/
theorem inducedCompactPictureKernel_trace_diagonal (f : C_c(R.zeroGroup, ℂ))
    (k : R.maximalCompact) :
    operatorTrace (P.inducedCompactPictureKernel δ ν μL μN f (k, k)) =
      ∫ z, ∫ n, P.inducedCompactPictureTraceIntegrand δ ν f (k, z, n) ∂μN ∂μL := by
  let := R.secondCountableTopology_zeroGroup
  let := R.secondCountableTopology
  let := R.locallyCompactSpace_zeroGroup
  let := R.locallyCompactSpace
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  have hN : IsClosed (P.nilradicalSubgroup : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  let : LocallyCompactSpace P.nilradicalSubgroup := hN.locallyCompactSpace
  let I := fun x => P.diagonalKernelIntegrand δ ν f (k, x)
  obtain ⟨S, hS, h0⟩ := P.exists_isCompact_diagonalKernelSupport δ ν f
  have hs : HasCompactSupport I := HasCompactSupport.intro hS (fun x hx => h0 x hx k)
  have hI : Continuous I :=
    (P.continuous_diagonalKernelIntegrand δ ν f).comp (continuous_const.prodMk continuous_id)
  have hi := hI.integrable_of_hasCompactSupport hs (μ := μL.prod μN)
  rw [P.inducedCompactPictureKernel_apply, ← fibreTrace_apply]
  change P.fibreTrace δ (∫ x, I x ∂(μL.prod μN)) = _
  rw [← (P.fibreTrace δ).integral_comp_comm hi,
    integral_prod _ ((P.fibreTrace δ).integrable_comp hi)]
  simp only [fibreTrace_apply]
  rfl

/-- In the finite-dimensional unitary compact picture, the trace of the integrated action
is a scalar integral over the compact, Levi, and nilradical factors, multiplied by the
scalar of the forward Haar formula. -/
theorem exists_pos_map_and_hasTraceOn_inducedCompactPictureTraceIntegrand
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] (hR : R.IsInnerType) (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) ∧
      ∀ {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ),
        let w := globalTestWeight (R.zeroReductive hR) (globalTestFunction_restrictToZeroGroup hR f)
        let I := P.inducedCompactPictureTraceIntegrand δ ν w
        Integrable I (R.maximalCompactHaar.prod (μL.prod μN)) ∧
          HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
            (((c : ℝ) : ℂ) * ∫ k, ∫ z, ∫ n, I (k, z, n) ∂μN ∂μL ∂R.maximalCompactHaar) := by
  obtain ⟨c, hc, hμ, h⟩ :=
    P.exists_pos_map_and_hasTraceOn_inducedCompactPictureKernel δ ν μ μL μN hR hδ
  refine ⟨c, hc, hμ,
    fun {χ} f => ⟨P.integrable_inducedCompactPictureTraceIntegrand δ ν μL μN _, ?_⟩⟩
  simpa only [P.inducedCompactPictureKernel_trace_diagonal δ ν μL μN] using (h f).2

/-- The compact-picture trace is a Haar-scaled scalar integral over the compact,
Levi, and nilradical factors. -/
theorem exists_pos_hasTraceOn_inducedCompactPictureTraceIntegrand
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] (hR : R.IsInnerType) (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ),
        let w := globalTestWeight (R.zeroReductive hR) (globalTestFunction_restrictToZeroGroup hR f)
        let I := P.inducedCompactPictureTraceIntegrand δ ν w
        Integrable I (R.maximalCompactHaar.prod (μL.prod μN)) ∧
          HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
            (((c : ℝ) : ℂ) * ∫ k, ∫ z, ∫ n, I (k, z, n) ∂μN ∂μL ∂R.maximalCompactHaar) := by
  obtain ⟨c, hc, _, h⟩ :=
    P.exists_pos_map_and_hasTraceOn_inducedCompactPictureTraceIntegrand δ ν μL μN μ hR hδ
  exact ⟨c, hc, fun f => h f⟩

end Langlands.RealReductive.ParabolicPair
