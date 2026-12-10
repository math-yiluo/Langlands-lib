import Langlands.Analysis.BoundarylessManifoldWeightedIntegral
import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterNormalization
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Algebra.Group.Compact

/-! # Smooth vectors from integrated test functions -/

noncomputable section

open Filter Function Langlands.Analysis MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ContDiff Manifold Pointwise Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G]

section JointAction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (π : G →* (V →L[ℂ] V)) (hπ : IsContinuousRepresentation π)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- A jointly continuous Hilbert action integrates smooth compactly supported tests. -/
def integratedManifoldTestAction :
    ManifoldTestFunction I G →ₗ[ℂ] (V →L[ℂ] V) :=
  (integratedCompactSupportAction π hπ μ).comp
    { toFun := fun f => ⟨⟨f.val, f.contMDiff.continuous⟩, f.hasCompactSupport⟩
      map_add' f q := CompactlySupportedContinuousMap.ext fun _ => rfl
      map_smul' c f := by
        apply CompactlySupportedContinuousMap.ext
        intro x
        rw [RingHom.id_apply, CompactlySupportedContinuousMap.smul_apply]
        rfl }

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [LieGroup I ∞ G] in
@[simp]
theorem integratedManifoldTestAction_apply (f : ManifoldTestFunction I G) (v : V) :
    integratedManifoldTestAction I π hπ μ f v = ∫ g, (f : G → ℂ) g • π g v ∂μ := rfl

variable [μ.IsMulLeftInvariant]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G] in
/-- Integrating a left translate follows integration by the group action. -/
theorem integratedManifoldTestAction_leftTranslate (g : G) (f : ManifoldTestFunction I G) :
    integratedManifoldTestAction I π hπ μ (leftTranslateManifoldTest I g f) =
      (π g).comp (integratedManifoldTestAction I π hπ μ f) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ext v
  have hv : Continuous (fun x : G => π x v) :=
    hπ.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun x => (f : G → ℂ) x • π x v) μ :=
    (f.contMDiff.continuous.smul hv).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  simp only [ContinuousLinearMap.comp_apply, integratedManifoldTestAction_apply,
    leftTranslateManifoldTest_apply]
  rw [← (π g).integral_comp_comm hi,
    ← integral_mul_left_eq_self (fun x => (f : G → ℂ) (g⁻¹ * x) • π x v) g]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul]

omit [SecondCountableTopology G] in
/-- Every integrated smooth test sends the Hilbert space into the smooth vectors. -/
theorem isSmoothVector_integratedManifoldTestAction (f : ManifoldTestFunction I G) (v : V) :
    IsSmoothVector I π (integratedManifoldTestAction I π hπ μ f v) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let w : C(G, V) := ⟨fun x => π x v, hπ.comp (continuous_id.prodMk continuous_const)⟩
  have heq : orbitMap π (integratedManifoldTestAction I π hπ μ f v) =
      fun p => ∫ x, (f : G → ℂ) (p⁻¹ * x) • w x ∂μ := by
    funext p
    exact (DFunLike.congr_fun (integratedManifoldTestAction_leftTranslate I π hπ μ p f) v).symm
  change ContMDiff I 𝓘(ℝ, V) ∞ (orbitMap π (integratedManifoldTestAction I π hπ μ f v))
  rw [heq]
  intro p₀
  obtain ⟨D, hDc, hD⟩ := exists_compact_mem_nhds p₀
  let S := D * tsupport (f : G → ℂ)
  have hSc : IsCompact S := hDc.mul f.hasCompactSupport
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  let ν : Measure G := μ.restrict S
  let : IsFiniteMeasure ν := ⟨by
    simpa only [ν, Measure.restrict_apply_univ] using hSc.measure_lt_top (μ := μ)⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let j : C(S, G) := ⟨Subtype.val, continuous_subtype_val⟩
  let k : G × G → ℂ := fun z => (f : G → ℂ) (z.1⁻¹ * z.2)
  have hk : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ k :=
    f.contMDiff.comp (contMDiff_fst.inv.mul contMDiff_snd)
  have hs := contMDiff_boundarylessWeightedIntegral I (ν.comap Subtype.val) (w.comp j) j I k hk
  apply (hs p₀).congr_of_eventuallyEq
  filter_upwards [hD] with p hp
  change (∫ x, (f : G → ℂ) (p⁻¹ * x) • w x ∂μ) =
    (∫ x : S, (f : G → ℂ) (p⁻¹ * x.val) • w x.val ∂(ν.comap Subtype.val))
  symm
  rw [integral_subtype_comap hSm (fun x => (f : G → ℂ) (p⁻¹ * x) • w x)]
  change (∫ x in S, (f : G → ℂ) (p⁻¹ * x) • w x ∂(μ.restrict S)) = _
  rw [Measure.restrict_restrict hSm, inter_self]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : (f : G → ℂ) (p⁻¹ * x) = 0 := by
    by_contra hne
    exact hx (mem_mul.mpr ⟨p, hp, p⁻¹ * x, subset_tsupport _ hne, mul_inv_cancel_left p x⟩)
  rw [hz, zero_smul]

/-- The integrated action of a smooth test into the smooth vectors of a jointly continuous action. -/
def smoothIntegratedManifoldTestAction (f : ManifoldTestFunction I G) :
    V →ₗ[ℂ] smoothVectors I π :=
  (integratedManifoldTestAction I π hπ μ f).toLinearMap.codRestrict _
    (isSmoothVector_integratedManifoldTestAction I π hπ μ f)

@[simp]
theorem coe_smoothIntegratedManifoldTestAction_apply (f : ManifoldTestFunction I G) (v : V) :
    (smoothIntegratedManifoldTestAction I π hπ μ f v : V) =
      integratedManifoldTestAction I π hπ μ f v := rfl

end JointAction

namespace IrreducibleUnitaryHilbertRepresentation

variable {K : Subgroup G} (π : IrreducibleUnitaryHilbertRepresentation G K)
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Every integrated smooth test sends the Hilbert space into the smooth vectors. -/
theorem isSmoothVector_integratedAction (f : ManifoldTestFunction I G) (v : π.Space) :
    IsSmoothVector I π.action (π.integratedAction I μ f v) :=
  isSmoothVector_integratedManifoldTestAction I π.action π.continuous_action μ f v

/-- The integrated action of a smooth test, with codomain the smooth vectors. -/
def smoothIntegratedAction (f : ManifoldTestFunction I G) :
    π.Space →ₗ[ℂ] smoothVectors I π.action :=
  (π.integratedAction I μ f).toLinearMap.codRestrict _ (π.isSmoothVector_integratedAction I μ f)

@[simp]
theorem coe_smoothIntegratedAction_apply (f : ManifoldTestFunction I G) (v : π.Space) :
    (π.smoothIntegratedAction I μ f v : π.Space) = π.integratedAction I μ f v := rfl

omit [I.Boundaryless] in
/-- Smooth test averages of a fixed vector approximate that vector in Hilbert norm. -/
theorem mem_closure_integratedAction_range (v : π.Space) :
    v ∈ closure (range fun f : ManifoldTestFunction I G => π.integratedAction I μ f v) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  rw [Metric.mem_closure_iff]
  intro ε hε
  let U : Set G := {x | ‖π.action x v - v‖ < ε / 2}
  have hw : Continuous (fun x => π.action x v) :=
    π.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hU : U ∈ 𝓝 (1 : G) :=
    (hw.sub continuous_const).norm.continuousAt (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨b, -, hbU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (1 : G)).mem_iff.mp hU
  let c : ℝ := ∫ x, b x ∂μ
  have hc : 0 < c := b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    b.hasCompactSupport (fun x => b.nonneg) (x := 1) (by simp)
  let k : G → ℝ := fun x => c⁻¹ * b x
  have hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k :=
    (c⁻¹ • ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff.comp b.contMDiff
  have hkS : tsupport k ⊆ tsupport b := tsupport_mul_subset_right
  have hkc : HasCompactSupport k :=
    b.hasCompactSupport.of_isClosed_subset isClosed_closure hkS
  have hki : Integrable k μ := hk.continuous.integrable_of_hasCompactSupport hkc
  have hkn : ∫ x, k x ∂μ = 1 := by
    change (∫ x, c⁻¹ * b x ∂μ) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hc.ne']
  let f : ManifoldTestFunction I G :=
    ⟨fun x => (k x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hk,
      hkc.comp_left Complex.ofReal_zero⟩
  let z := π.integratedAction I μ f v
  refine ⟨z, ⟨f, rfl⟩, ?_⟩
  have hzi : Integrable (fun x => k x • π.action x v) μ :=
    (hk.continuous.smul hw).integrable_of_hasCompactSupport hkc.smul_right
  have hz : z - v = ∫ x, k x • (π.action x v - v) ∂μ := by
    change (∫ x, (k x : ℂ) • π.action x v ∂μ) - v = _
    have hcoe (x : G) : (k x : ℂ) • π.action x v = k x • π.action x v :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    simp only [hcoe, smul_sub, integral_sub hzi (hki.smul_const v),
      integral_smul_const, hkn, one_smul]
  have hbound : ‖z - v‖ ≤ ε / 2 := by
    rw [hz]
    calc
      _ ≤ ∫ x, k x * (ε / 2) ∂μ := by
        apply norm_integral_le_of_norm_le (hki.mul_const (ε / 2))
        refine Eventually.of_forall fun x => ?_
        have hpos : 0 ≤ k x := mul_nonneg (inv_nonneg.mpr hc.le) b.nonneg
        rw [norm_smul, Real.norm_of_nonneg hpos]
        by_cases hx : k x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left (show ‖π.action x v - v‖ < ε / 2 from
            hbU (hkS (subset_tsupport _ hx))).le hpos
      _ = ε / 2 := by rw [integral_mul_const, hkn, one_mul]
  rw [dist_comm, dist_eq_norm]
  exact hbound.trans_lt (half_lt_self hε)

include μ in
/-- The smooth vectors are dense in the representation's Hilbert space. -/
theorem dense_smoothVectors : Dense (smoothVectors I π.action : Set π.Space) := by
  intro v
  refine closure_mono ?_ (π.mem_closure_integratedAction_range I μ v)
  rintro _ ⟨f, rfl⟩
  exact π.isSmoothVector_integratedAction I μ f v

end IrreducibleUnitaryHilbertRepresentation

end Langlands.Archimedean
