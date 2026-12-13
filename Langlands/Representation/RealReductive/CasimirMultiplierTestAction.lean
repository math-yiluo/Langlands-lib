import Langlands.Representation.RealReductive.CasimirMultiplierShift
import Langlands.Representation.RealReductive.CompactCasimirTestSpectrum
import Langlands.Representation.RealReductive.SmoothCartanTestWave

/-! # The Casimir multiplier action on bi-`K`-finite tests -/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory Set
open scoped Classical ContDiff DirectSum ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

theorem CasimirMultiplier.abs_le_radius_of_profile_ne_zero (α : CasimirMultiplier) {t : ℝ}
    (ht : α.profile t ≠ 0) : |t| ≤ α.radius :=
  abs_le.mpr (α.support_profile_subset ht)

namespace RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant]

local notation "D" => R.smoothTestFunctions
local notation "K" => R.maximalCompact
local notation "j" => R.smoothTestToL2 μ
local notation "E" => B.compactCasimirTestEigenspace

theorem cartanTestWaveAverageOnTests_leftTranslate (g : G) (b : ℝ) {a : ℝ → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) (f : D) :
    B.cartanTestWaveAverageOnTests μ b a ha hc (R.leftTranslateSmoothTest g f) =
      R.leftTranslateSmoothTest g (B.cartanTestWaveAverageOnTests μ b a ha hc f) := by
  apply R.smoothTestToL2_injective μ
  simp only [B.smoothTestToL2_cartanTestWaveAverageOnTests (μ := μ),
    R.smoothTestToL2_leftTranslateSmoothTest]
  exact DFunLike.congr_fun (B.cartanTestWaveAverage_commute_leftTranslate μ g b ha hc).eq (j f)

theorem cartanTestWaveAverageOnTests_rightCompact (k : K) (b : ℝ) {a : ℝ → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) (f : D) :
    B.cartanTestWaveAverageOnTests μ b a ha hc (R.rightTranslateTest k f) =
      R.rightTranslateTest k (B.cartanTestWaveAverageOnTests μ b a ha hc f) := by
  apply R.smoothTestToL2_injective μ
  simp only [← R.rightTranslateSmoothTestEquiv_apply,
    B.smoothTestToL2_cartanTestWaveAverageOnTests (μ := μ),
    R.smoothTestToL2_rightTranslateSmoothTestEquiv]
  exact DFunLike.congr_fun (B.cartanTestWaveAverage_commute_rightCompact μ k b ha hc).eq (j f)

theorem cartanTestWaveAverageOnTests_mem_biKFiniteTestFunctions (b : ℝ) {a : ℝ → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) (f : D)
    (hf : (f : G → ℂ) ∈ R.biKFiniteTestFunctions) :
    (B.cartanTestWaveAverageOnTests μ b a ha hc f : G → ℂ) ∈ R.biKFiniteTestFunctions := by
  let T := B.cartanTestWaveAverageOnTests μ b a ha hc
  let W := R.compactTestOrbitSpan f
  let : FiniteDimensional ℂ W := R.finiteDimensional_compactTestOrbitSpan f hf
  refine ⟨(T f).2, W.map ((D).subtype.comp T),
    (Submodule.fg_iff_finiteDimensional W).2 inferInstance |>.map _, ?_⟩
  rintro ⟨k, l⟩
  refine ⟨R.leftTranslateSmoothTest (k⁻¹ : K) (R.rightTranslateTest (l : G) f),
    Submodule.subset_span ⟨(k⁻¹, l), rfl⟩, ?_⟩
  change (T (R.leftTranslateSmoothTest (k⁻¹ : K) (R.rightTranslateTest (l : G) f)) : G → ℂ) = _
  simp only [T, B.cartanTestWaveAverageOnTests_leftTranslate, B.cartanTestWaveAverageOnTests_rightCompact]
  funext x
  simp

/-- The wave average with the shift for a compact-Casimir eigenvalue.
The shift converts `b - S⁻¹` to the action of the full Casimir on that eigenspace. -/
def casimirWaveAverageOnTests (lam : ℝ) (α : CasimirMultiplier) : Module.End ℂ D :=
  B.cartanTestWaveAverageOnTests μ (1 - 2 * lam) α.profile α.contDiff_profile.continuous
    α.hasCompactSupport_profile

private def biKFiniteTestInclusion : R.biKFiniteTestFunctions →ₗ[ℂ] D :=
  R.biKFiniteTestFunctions.subtype.codRestrict D fun f => f.2.1

private def biKFiniteEigenspaceExpansion :
    R.biKFiniteTestFunctions →ₗ[ℂ] (⨁ lam : ℝ, E lam) :=
  B.compactCasimirTestEigenspaceSumEquiv.symm.toLinearMap.comp
    ((biKFiniteTestInclusion (R := R)).codRestrict (DirectSum.coeLinearMap E).range fun f =>
      B.mem_range_compactCasimirTestEigenspaceSum μ (biKFiniteTestInclusion f) f.2)

private def casimirMultiplierSmoothTestAction (α : CasimirMultiplier) :
    R.biKFiniteTestFunctions →ₗ[ℂ] D :=
  (DirectSum.toModule ℂ ℝ D fun lam => (B.casimirWaveAverageOnTests μ lam α).comp
    (E lam).subtype).comp (B.biKFiniteEigenspaceExpansion μ)

set_option synthInstance.maxHeartbeats 80000 in
private theorem casimirMultiplierSmoothTestAction_eq_sum (α : CasimirMultiplier)
    (f : R.biKFiniteTestFunctions) {n : ℕ} (lam : Fin n → ℝ) (ψ : Fin n → D)
    (hψ : ∀ i, ψ i ∈ E (lam i))
    (hf : (f : G → ℂ) = ((∑ i, ψ i : D) : G → ℂ)) :
    B.casimirMultiplierSmoothTestAction μ α f =
      ∑ i, B.casimirWaveAverageOnTests μ (lam i) α (ψ i) := by
  let z : ⨁ l : ℝ, E l :=
    ∑ i, DirectSum.lof ℂ ℝ (fun l : ℝ => ↥(E l)) (lam i) ⟨ψ i, hψ i⟩
  have hsum : (B.compactCasimirTestEigenspaceSumEquiv z :
      (DirectSum.coeLinearMap E).range) =
      ⟨biKFiniteTestInclusion f,
        B.mem_range_compactCasimirTestEigenspaceSum μ (biKFiniteTestInclusion f) f.2⟩ := by
    apply Subtype.ext
    change (DirectSum.coeLinearMap E) z = biKFiniteTestInclusion f
    rw [map_sum]
    simp only [DirectSum.coeLinearMap_lof]
    exact Subtype.ext hf.symm
  have hz : B.biKFiniteEigenspaceExpansion μ f = z := by
    unfold biKFiniteEigenspaceExpansion
    change B.compactCasimirTestEigenspaceSumEquiv.symm
      ⟨biKFiniteTestInclusion f, B.mem_range_compactCasimirTestEigenspaceSum μ
        (biKFiniteTestInclusion f) f.2⟩ = z
    rw [← hsum, LinearEquiv.symm_apply_apply]
  rw [casimirMultiplierSmoothTestAction, LinearMap.comp_apply, hz, map_sum]
  simp only [DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.subtype_apply]

private theorem casimirMultiplierSmoothTestAction_mem_biKFiniteTestFunctions (α : CasimirMultiplier)
    (f : R.biKFiniteTestFunctions) :
    (B.casimirMultiplierSmoothTestAction μ α f : G → ℂ) ∈ R.biKFiniteTestFunctions := by
  obtain ⟨n, lam, ψ, hψ, hf⟩ :=
    B.exists_sum_compactCasimirTestEigenspace μ (biKFiniteTestInclusion f) f.2
  let : FiniteDimensional ℂ (R.compactTestOrbitSpan (biKFiniteTestInclusion f)) :=
    R.finiteDimensional_compactTestOrbitSpan (biKFiniteTestInclusion f) f.2
  rw [B.casimirMultiplierSmoothTestAction_eq_sum μ α f lam ψ (fun i => (hψ i).2)
    (congrArg Subtype.val hf), Submodule.coe_sum]
  exact Submodule.sum_mem _ fun i _ =>
    B.cartanTestWaveAverageOnTests_mem_biKFiniteTestFunctions μ _ _ _ _
      (R.mem_biKFiniteTestFunctions_of_mem_compactTestOrbitSpan (hψ i).1)

/-- The Casimir profile acts on each compact-Casimir component by the corresponding
shifted wave average, giving a linear endomorphism of the bi-`K`-finite tests. -/
def casimirMultiplierTestAction (α : CasimirMultiplier) :
    Module.End ℂ R.biKFiniteTestFunctions :=
  ((D).subtype.comp (B.casimirMultiplierSmoothTestAction μ α)).codRestrict _
    (B.casimirMultiplierSmoothTestAction_mem_biKFiniteTestFunctions μ α)

theorem casimirMultiplierTestAction_eq_sum (α : CasimirMultiplier)
    (f : R.biKFiniteTestFunctions) {n : ℕ} (lam : Fin n → ℝ) (ψ : Fin n → D)
    (hψ : ∀ i, ψ i ∈ E (lam i))
    (hf : (f : G → ℂ) = ((∑ i, ψ i : D) : G → ℂ)) :
    (B.casimirMultiplierTestAction μ α f : G → ℂ) =
      ∑ i, (B.casimirWaveAverageOnTests μ (lam i) α (ψ i) : G → ℂ) := by
  change (B.casimirMultiplierSmoothTestAction μ α f : G → ℂ) = _
  rw [B.casimirMultiplierSmoothTestAction_eq_sum μ α f lam ψ hψ hf, Submodule.coe_sum]

theorem tsupport_casimirMultiplierTestAction_subset (α : CasimirMultiplier)
    (f : R.biKFiniteTestFunctions) {r : ℝ} (hr : 0 ≤ r)
    (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) :
    tsupport (B.casimirMultiplierTestAction μ α f : G → ℂ) ⊆ R.cartanTube B (r + α.radius) := by
  let := R.t2Space
  obtain ⟨n, lam, ψ, hψ, hf'⟩ :=
    B.exists_sum_compactCasimirTestEigenspace μ (biKFiniteTestInclusion f) f.2
  rw [B.casimirMultiplierTestAction_eq_sum μ α f lam ψ (fun i => (hψ i).2)
    (congrArg Subtype.val hf')]
  apply closure_minimal _ (B.isCompact_cartanTube _).isClosed
  intro x hx
  by_contra hn
  apply hx
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport (fun hi => hn ?_)
  exact B.tsupport_cartanTestWaveAverageOnTests_subset μ hr α.radius_nonneg (ψ i)
    (B.tsupport_subset_cartanTube_of_mem_compactTestOrbitSpan hr hf (hψ i).1)
    (1 - 2 * lam i) α.contDiff_profile.continuous α.hasCompactSupport_profile
    (fun _ hs => α.abs_le_radius_of_profile_ne_zero hs) hi

end RealReductiveGroup.CasimirForm
end Langlands.RealReductive
