import Langlands.Representation.Archimedean.CartanRadialDistribution
import Langlands.Representation.Archimedean.HarishChandraRegularTraceRestriction

/-! # Central equations for Haar representatives on the regular locus -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]

local notation "I" => 𝓘(ℝ, E)
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ U
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)
local notation "L" => leftRegularTestEnvelopingAction (G := G) I

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- The regular representative has compact smooth test germs that are conjugation invariant
and satisfy the prescribed pointwise right central equations. -/
def HasRegularEigenfunctionGerms (Θ : G → ℂ) (ξ : Z → ℂ) : Prop :=
  ∀ x ∈ Reg, ∃ f : Test, (f : G → ℂ) =ᶠ[𝓝 x] Θ ∧
    IsConjugationInvariantNear (f : G → ℂ) x ∧
    ∀ z : Z, rightEnvelopingEvaluation x f z.val = ξ z * f.val x

/-- A smooth representative determined by tests on the regular set is invariant
under conjugation between regular points. -/
theorem IsSmoothHaarRepresentativeOn.conjugation_eq_on_regular
    (μ : Measure G) [μ.IsHaarMeasure] {T : Test →ₗ[ℂ] ℂ}
    (hG : IsHarishChandraClass (G := G) I) (hT : IsConjugationInvariantDistribution I T)
    {Θ : G → ℂ} (hΘ : IsSmoothHaarRepresentativeOn I μ T Reg Θ)
    (g y : G) (hg : g ∈ Reg) (hy : y * g * y⁻¹ ∈ Reg) :
    Θ (y * g * y⁻¹) = Θ g := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace E := ModelWithCorners.locallyCompactSpace I
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let k := (Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)
  let O := Reg ∩ k ⁻¹' Reg
  have hregOpen : IsOpen Reg := isOpen_setOf_isHarishChandraRegular I
  have hO : IsOpen O := hregOpen.inter (hregOpen.preimage k.continuous)
  have hμ : MeasurePreserving k μ μ :=
    ⟨k.continuous.measurable, map_conjugation_eq_of_harishChandraClass I hG μ y⟩
  have htest (φ : Test) (hφ : tsupport (φ : G → ℂ) ⊆ O) :
      Integrable (fun x => φ.val x * Θ (k x)) μ ∧ Integrable (fun x => φ.val x * Θ x) μ ∧
      (∫ x, φ.val x * Θ (k x) ∂μ) = ∫ x, φ.val x * Θ x ∂μ := by
    let ψ := conjugateManifoldTest I y⁻¹ φ
    have hψ : (ψ : G → ℂ) = (φ : G → ℂ) ∘ k.symm := by
      ext x
      change φ.val (y⁻¹ * x * (y⁻¹)⁻¹) = φ.val (y⁻¹ * (x * (y⁻¹)⁻¹))
      rw [mul_assoc]
    have hψk (x : G) : ψ.val (k x) = φ.val x := by
      rw [hψ, Function.comp_apply, k.symm_apply_apply]
    have hs : tsupport (ψ : G → ℂ) ⊆ Reg := by
      rw [hψ]
      intro x hx
      have hx' := hφ (tsupport_comp_subset_preimage (φ : G → ℂ) k.symm.continuous hx)
      exact k.apply_symm_apply x ▸ hx'.2
    obtain ⟨hψi, hψT⟩ := hΘ.2.2 ψ hs
    obtain ⟨hφi, hφT⟩ := hΘ.2.2 φ (hφ.trans Set.inter_subset_left)
    refine ⟨?_, hφi, ?_⟩
    · simpa only [Function.comp_def, hψk] using hμ.integrable_comp_of_integrable hψi
    · calc
        _ = ∫ x, ψ.val x * Θ x ∂μ := by
          simpa only [hψk] using hμ.integral_comp k.measurableEmbedding (fun x => ψ.val x * Θ x)
        _ = T ψ := hψT.symm
        _ = T φ := hT.2 y⁻¹ φ
        _ = _ := hφT
  have h₁ : ContinuousOn (Θ ∘ k) O :=
    hΘ.1.continuousOn.comp k.continuous.continuousOn (fun _ hx => hx.2)
  have h₂ : ContinuousOn Θ O := hΘ.1.continuousOn.mono (fun _ hx => hx.1)
  have hae : ∀ᵐ x ∂μ, x ∈ O → ((Θ ∘ k) - Θ) x = 0 := by
    apply hO.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((h₁.sub h₂).locallyIntegrableOn hO.measurableSet)
    intro f hf hs hfs
    let φ : Test := ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf,
      hs.comp_left Complex.ofReal_zero⟩
    obtain ⟨hi, hj, heq⟩ := htest φ ((tsupport_comp_subset Complex.ofReal_zero f).trans hfs)
    simp only [Pi.sub_apply, Complex.real_smul, mul_sub, Function.comp_apply]
    change (∫ x, φ.val x * Θ (k x) - φ.val x * Θ x ∂μ) = 0
    rw [integral_sub hi hj, heq, sub_self]
  exact Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hO.measurableSet).mpr (hae.mono fun _ hx hxO => sub_eq_zero.mp (hx hxO)))
    hO h₁ h₂ (show g ∈ O from ⟨hg, hy⟩)

/-- Local regularity and integration by parts identify the central equations
using only tests supported in the regular locus. -/
theorem IsConjugationInvariantDistribution.exists_regularEigenfunctionGerms
    (μ : Measure G) [μ.IsHaarMeasure] {T : Test →ₗ[ℂ] ℂ}
    (hG : IsHarishChandraClass (G := G) I) (hright : μ.IsMulRightInvariant)
    (hT : IsConjugationInvariantDistribution I T) {ξ : Z → ℂ}
    (hcentral : HasDistributionCentralCharacter T ξ) :
    ∃ Θ : G → ℂ, IsSmoothHaarRepresentativeOn I μ T Reg Θ ∧
      HasRegularEigenfunctionGerms (E := E) Θ ξ := by
  have hEigen : IsHarishChandraInvariantEigendistribution I T := by
    refine ⟨hT, fun z hz => ?_⟩
    let z₀ : Z := ⟨z, Subalgebra.mem_center_iff.mpr fun u => (hz u).symm⟩
    exact ⟨ξ z₀, hcentral z₀⟩
  have hLocal := hEigen.hasSmoothLocalHaarDensityOn_regular I hG μ
  obtain ⟨Θ, hΘ⟩ := hLocal.exists_smoothHaarRepresentative I μ
  refine ⟨Θ, hΘ, fun x hx => ?_⟩
  obtain ⟨O, hxO, hO, f, hf⟩ := hLocal.exists_test_eqOn μ hΘ.1.continuousOn hΘ.2.2 hx
  refine ⟨f, hf.eventuallyEq_of_mem (O.isOpen.mem_nhds hxO), ⟨O, O.isOpen, hxO, ?_⟩, ?_⟩
  · intro g y hg hy
    rw [hf hy, hf hg]
    exact hΘ.conjugation_eq_on_regular μ hG hT g y (hO hg) (hO hy)
  · intro z
    change (rightRegularTestEnvelopingAction (E := E) z.val f : G → ℂ) x = ξ z * f.val x
    let : LocallyCompactSpace E := ModelWithCorners.locallyCompactSpace I
    let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    have hc : Continuous (fun g => ξ z * f.val g) :=
      continuous_const.mul f.contMDiff.continuous
    refine eqOn_rightRegularTestEnvelopingAction_of_local_pairing μ hright hG.2.2.1 O.isOpen
      f hc.continuousOn z.val (fun a => (Subalgebra.mem_center_iff.mp z.property a).symm) ?_ hxO
    intro φ hφ
    have hL : tsupport (L z.val φ : G → ℂ) ⊆ O :=
      (tsupport_leftRegularTestEnvelopingAction_subset I z.val φ).trans hφ
    refine ⟨(φ.contMDiff.continuous.mul hc).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right, ?_⟩
    calc
      (∫ g, (L z.val φ).val g * f.val g ∂μ) = T (L z.val φ) := by
        rw [integral_test_eq_of_eqOn μ hf _ hL, (hΘ.2.2 _ (hL.trans hO)).2]
      _ = ξ z * T φ := hcentral z φ
      _ = ∫ g, φ.val g * (ξ z * f.val g) ∂μ := by
        rw [(hΘ.2.2 φ (hφ.trans hO)).2, ← integral_test_eq_of_eqOn μ hf φ hφ, ← integral_const_mul]
        simp only [mul_left_comm (ξ z) (φ.val _)]

end Langlands.Archimedean
