import Langlands.Representation.Archimedean.HarishChandraCentralTestTransposition
import Langlands.Representation.Archimedean.HarishChandraRegularHaarDensity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Pointwise central equations for regular Haar densities -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G]

local notation "I" => 𝓘(ℝ, E)
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "Test" => ManifoldTestFunction I G
local notation "L" => leftRegularTestEnvelopingAction (G := G) I
local notation "R" => rightRegularTestEnvelopingAction (E := E) (G := G)
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

section Statement

variable [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G]

/-- Every regular point admits a smooth compact test that agrees locally with a
continuous Haar representative of the eigendistribution. On that same
neighborhood its right central equations have the distribution's eigenvalues. -/
def HarishChandraRegularEigenfunctionStatement
    [T2Space G] [SecondCountableTopology G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] : Prop :=
  IsHarishChandraClass (G := G) I → μ.IsMulRightInvariant →
  ∀ (T : Test →ₗ[ℂ] ℂ) (Θ : G → ℂ), IsHarishChandraInvariantEigendistribution I T →
    ContinuousOn Θ Reg →
    (∀ φ : Test, Integrable (fun g ↦ φ.val g * Θ g) μ ∧
      T φ = ∫ g, φ.val g * Θ g ∂μ) →
    ∀ x ∈ Reg, ∃ V : Opens G, x ∈ V ∧ (V : Set G) ⊆ Reg ∧
      ∃ f : Test, EqOn (f : G → ℂ) Θ V ∧
        ∀ (z : U) (c : ℂ), (∀ a, Commute z a) →
          (∀ φ : Test, T (L z φ) = c * T φ) →
          EqOn (R z f : G → ℂ) (fun g ↦ c * f.val g) V

end Statement

variable [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure G) [μ.IsHaarMeasure]

private theorem eqOn_of_test_integrals_eq {V : Set G} (hV : IsOpen V)
    {a b : G → ℂ} (ha : ContinuousOn a V) (hb : ContinuousOn b V)
    (h : ∀ φ : Test, tsupport (φ : G → ℂ) ⊆ V →
      Integrable (fun g ↦ φ.val g * a g) μ ∧ Integrable (fun g ↦ φ.val g * b g) μ ∧
      (∫ g, φ.val g * a g ∂μ) = ∫ g, φ.val g * b g ∂μ) :
    EqOn a b V := by
  let : LocallyCompactSpace E := ModelWithCorners.locallyCompactSpace I
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hae : ∀ᵐ g ∂μ, g ∈ V → (a - b) g = 0 := by
    apply hV.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((ha.sub hb).locallyIntegrableOn hV.measurableSet)
    intro φ hφs hφc hφV
    let φℂ : Test := ⟨fun g ↦ (φ g : ℂ),
      Complex.ofRealCLM.contDiff.contMDiff.comp hφs, hφc.comp_left Complex.ofReal_zero⟩
    obtain ⟨hi, hj, heq⟩ := h φℂ ((tsupport_comp_subset Complex.ofReal_zero φ).trans hφV)
    simp only [Pi.sub_apply, Complex.real_smul, mul_sub]
    rw [integral_sub hi hj, heq, sub_self]
  exact Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hV.measurableSet).mpr (hae.mono fun _ hg hgV ↦ sub_eq_zero.mp (hg hgV)))
    hV ha hb

omit [FiniteDimensional ℝ E] [Group G] [T2Space G] [SecondCountableTopology G]
  [LieGroup I ∞ G] [BorelSpace G] [μ.IsHaarMeasure] in
/-- A compact test supported in `V` gives the same pairing with two functions
that agree on `V`. -/
theorem integral_test_eq_of_eqOn {V : Set G} {a b : G → ℂ} (h : EqOn a b V)
    (φ : Test) (hφ : tsupport (φ : G → ℂ) ⊆ V) :
    (∫ g, φ.val g * a g ∂μ) = ∫ g, φ.val g * b g ∂μ := by
  apply integral_congr_ae
  refine ae_of_all μ fun g ↦ ?_
  change φ.val g * a g = φ.val g * b g
  by_cases hg : g ∈ V
  · rw [h hg]
  · rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hg (hφ hmem)), zero_mul, zero_mul]

/-- A continuous representative on an open set with smooth local Haar densities
agrees near each point with a smooth compact test. -/
theorem HasSmoothLocalHaarDensityOn.exists_test_eqOn
    {T : Test →ₗ[ℂ] ℂ} {S : Set G} (hT : HasSmoothLocalHaarDensityOn I T μ S)
    {Θ : G → ℂ} (hΘ : ContinuousOn Θ S)
    (hrep : ∀ φ : Test, tsupport (φ : G → ℂ) ⊆ S →
      Integrable (fun g ↦ φ.val g * Θ g) μ ∧ T φ = ∫ g, φ.val g * Θ g ∂μ)
    {x : G} (hx : x ∈ S) :
    ∃ V : Opens G, x ∈ V ∧ (V : Set G) ⊆ S ∧ ∃ f : Test, EqOn (f : G → ℂ) Θ V := by
  let : LocallyCompactSpace E := ModelWithCorners.locallyCompactSpace I
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  obtain ⟨V, hxV, hVS, v, hvs, hvrep⟩ := hT x hx
  have hEq : EqOn v Θ V := by
    apply eqOn_of_test_integrals_eq (E := E) μ V.isOpen hvs.continuousOn (hΘ.mono hVS)
    intro φ hφ
    exact ⟨(hvrep φ hφ).1, (hrep φ (hφ.trans hVS)).1,
      (hvrep φ hφ).2.symm.trans (hrep φ (hφ.trans hVS)).2⟩
  obtain ⟨K, hKx, hKV, hK⟩ := local_compact_nhds (V.isOpen.mem_nhds hxV)
  have hxK : ({x} : Set G) ⊆ interior K :=
    singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hKx)
  obtain ⟨χ, hχone, hχzero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I isClosed_singleton hxK (n := ⊤)
  rw [nhdsSet_singleton] at hχone
  let f₀ : G → ℂ := (χ : G → ℝ) • v
  have hfK : tsupport f₀ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro g hg
    by_contra hgK
    change χ g • v g ≠ 0 at hg
    simp [hχzero g hgK] at hg
  have hfs : ContMDiff I 𝓘(ℝ, ℂ) ∞ f₀ := by
    apply contMDiff_of_tsupport
    intro g hg
    have hvAt := hvs.contMDiffAt (V.isOpen.mem_nhds (hKV (hfK hg)))
    exact χ.contMDiff.contMDiffAt.smul hvAt
  let f : Test := ⟨f₀, hfs, hK.of_isClosed_subset (isClosed_tsupport f₀) hfK⟩
  have hneigh : (V : Set G) ∩ {g | χ g = 1} ∈ 𝓝 x :=
    inter_mem (V.isOpen.mem_nhds hxV) hχone
  obtain ⟨W, hWVχ, hWo, hxW⟩ := mem_nhds_iff.mp hneigh
  have hWV : W ⊆ V := hWVχ.trans inter_subset_left
  have hfEq : EqOn (f : G → ℂ) Θ W := by
    intro g hg
    change χ g • v g = Θ g
    have hχg : χ g = 1 := (hWVχ hg).2
    rw [hχg, one_smul, hEq (hWV hg)]
  exact ⟨⟨W, hWo⟩, hxW, hWV.trans hVS, f, hfEq⟩

/-- Local test pairings against a left central derivative determine the right
central derivative of a smooth representative. -/
theorem eqOn_rightRegularTestEnvelopingAction_of_local_pairing
    (hright : μ.IsMulRightInvariant) (hinner : HasInnerComplexAdjoint (G := G) I)
    {V : Set G} (hV : IsOpen V) (f : Test) {Ψ : G → ℂ} (hΨ : ContinuousOn Ψ V)
    (z : U) (hz : ∀ a, Commute z a)
    (hpair : ∀ φ : Test, tsupport (φ : G → ℂ) ⊆ V →
      Integrable (fun g ↦ φ.val g * Ψ g) μ ∧
      (∫ g, (L z φ).val g * f.val g ∂μ) = ∫ g, φ.val g * Ψ g ∂μ) :
    EqOn (R z f : G → ℂ) Ψ V := by
  let : LocallyCompactSpace E := ModelWithCorners.locallyCompactSpace I
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  apply eqOn_of_test_integrals_eq (E := E) μ hV (R z f).contMDiff.continuous.continuousOn hΨ
  intro φ hφ
  have hcont := φ.contMDiff.continuous.mul (R z f).contMDiff.continuous
  have hi := hcont.integrable_of_hasCompactSupport (μ := μ) φ.hasCompactSupport.mul_right
  refine ⟨hi, (hpair φ hφ).1, ?_⟩
  calc
    (∫ g, φ.val g * (R z f).val g ∂μ) = ∫ g, (R z f).val g * φ.val g ∂μ := by
      simp only [mul_comm]
    _ = ∫ g, f.val g * (L z φ).val g ∂μ :=
      harishChandraCentralTestTransposition μ hright inferInstance hinner z hz f φ
    _ = ∫ g, (L z φ).val g * f.val g ∂μ := by simp only [mul_comm]
    _ = ∫ g, φ.val g * Ψ g ∂μ := (hpair φ hφ).2

theorem harishChandraRegularEigenfunction : HarishChandraRegularEigenfunctionStatement
    (E := E) μ := by
  intro hG hright T Θ hT hΘ hrep x hx
  let hlocal := hT.hasSmoothLocalHaarDensityOn_regular I hG μ
  obtain ⟨V, hxV, hVReg, f, hfEq⟩ :=
    hlocal.exists_test_eqOn μ hΘ (fun φ _ ↦ hrep φ) hx
  refine ⟨V, hxV, hVReg, f, hfEq, fun z c hz hc ↦ ?_⟩
  let : LocallyCompactSpace E := ModelWithCorners.locallyCompactSpace I
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hcont : Continuous (fun g => c * f.val g) :=
    continuous_const.mul f.contMDiff.continuous
  apply eqOn_rightRegularTestEnvelopingAction_of_local_pairing μ hright hG.2.2.1
    V.isOpen f hcont.continuousOn z hz
  intro φ hφ
  have supportL : tsupport (L z φ : G → ℂ) ⊆ V :=
    (tsupport_leftRegularTestEnvelopingAction_subset I z φ).trans hφ
  have hi := (φ.contMDiff.continuous.mul hcont).integrable_of_hasCompactSupport
    (μ := μ) φ.hasCompactSupport.mul_right
  refine ⟨hi, ?_⟩
  calc
    (∫ g, (L z φ).val g * f.val g ∂μ) = T (L z φ) := by
      rw [(hrep (L z φ)).2]
      exact integral_test_eq_of_eqOn μ hfEq (L z φ) supportL
    _ = c * T φ := hc φ
    _ = ∫ g, φ.val g * (c * f.val g) ∂μ := by
      rw [(hrep φ).2, ← integral_const_mul]
      simp only [mul_left_comm c (φ.val _)]
      exact integral_test_eq_of_eqOn (E := E) μ
        (fun g hg ↦ congrArg (c * ·) (hfEq hg).symm) φ hφ

end Langlands.Archimedean
