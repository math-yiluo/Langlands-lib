import Langlands.Global.GeneralLinearResidualDatumAlignedShift

/-! # Transverse limits of the grouped interval numerator -/
noncomputable section
open Complex Filter Langlands.Analysis MeasureTheory Metric Set Submodule NumberField
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
namespace HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- An auxiliary complex line through a point of the contour, moving the
intervals by their indices and preserving their internal spacings. -/
def perturbedLine (x : D.Centre) (u w : E) (ζ z : ℂ) : Fin b → ℂ :=
  D.lineParameter x u w ζ + z • D.blockDirection

theorem tendsto_perturbedLine (x : D.Centre) (u w : E) (ζ : ℂ) :
    Tendsto (D.perturbedLine x u w ζ) (𝓝[≠] 0) (𝓝 (D.lineParameter x u w ζ)) := by
  have h : Continuous (D.perturbedLine x u w ζ) := by unfold perturbedLine; fun_prop
  simpa only [perturbedLine, zero_smul, add_zero] using
    ((h.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))

theorem eventually_alignedDenominator_ne (t : Fin D.k → ℤ) (P : Finset (Fin D.k × Fin D.k))
    (hP : ∀ p ∈ P, p.1 ≠ p.2) (x : D.Centre) (u w : E) (ζ : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), D.alignedDenominator t P (D.perturbedLine x u w ζ z) ≠ 0 := by
  obtain ⟨A, hA, h⟩ := (D.alignedPairs_transverse t P hP 1).factor
  obtain ⟨q, hq⟩ := h (D.lineParameter x u w ζ)
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ p ∈ D.alignedPairs t P 1, z ≠ q p := by
    rw [eventually_all_finset]
    intro p _
    by_cases hp : 0 = q p
    · rw [← hp]
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds hp).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev] with z hz
  have he := hq z
  rw [D.restrictBlocks_perturbed] at he
  rw [perturbedLine, alignedDenominator, he]
  exact mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr (hz p hp))

end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd}
    {D : HeightIntervalChart b} {f : (Fin b → ℝ) → ℂ} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {hu : ‖u‖ = 1} {l r : ℝ}
    {t : Fin D.k → ℤ} {P : Finset (Fin D.k × Fin D.k)} {U : Set (Fin b → ℂ)}
    {W : Finset (Equiv.Perm (Fin b))} {term : Equiv.Perm (Fin b) → (Fin b → ℂ) → ℂ}

/-- The regular numerator in the wall formula is also recovered by a
punctured limit at every point of the closed strip. -/
theorem HasAlignedStripBounds.exists_regular_limit
    (h : C.HasAlignedStripBounds f x hu l r t P U W term)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
    (hP : ∀ p ∈ P, p.1 ≠ p.2) (hU : IsOpen U)
    (hc : HasPermutationCancellation (D.alignedPairs t P 0) (D.alignedPairs t P 1) W term U) :
    ∃ g : (ℝ ∙ u)ᗮ → ℂ → ℂ, IsRegularIntervalStrip hu l r g ∧
      (∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r →
        Tendsto (fun z => let s := D.perturbedLine x u w ζ z
                          D.alignedPoleProduct t P s * ∑ j ∈ W, term j s)
          (𝓝[≠] 0) (𝓝 (g w ζ))) ∧
      ∀ a ∈ Icc l r, intervalCentreWallIntegrand hu
        (fun w ζ => g w ζ / D.alignedPoleProduct t P (D.lineParameter x u w ζ)) a =ᵐ[volume]
          D.wallPermutationSum x u a W term := by
  obtain ⟨G, hdG, _, hval, hreg⟩ := h.exists_regular hf hs hD hP hU hc
  obtain ⟨_, R, _, _, hR, _, hdisc⟩ := h
  have hmem (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) (hζ : ζ.re ∈ Icc l r) : D.lineParameter x u w ζ ∈ U := by
    simpa using (hdisc w ζ hζ 0 (mem_closedBall_self (by positivity))).1
  refine ⟨fun w ζ => G (D.lineParameter x u w ζ), hreg, ?_, fun a ha => ?_⟩
  · intro w ζ hζ
    have ho := hU.preimage D.differentiable_restrictBlocks.continuous
    have hm : D.lineParameter x u w ζ ∈ D.restrictBlocks ⁻¹' U := by
      rw [mem_preimage, D.restrictBlocks_lineParameter]
      exact hmem w ζ hζ
    have ht := D.tendsto_perturbedLine x u w ζ
    apply ((hdG.continuousOn.continuousAt (ho.mem_nhds hm)).tendsto.comp ht).congr'
    filter_upwards [ht.eventually (hU.mem_nhds (hmem w ζ hζ)),
      D.eventually_alignedDenominator_ne t P hP x u w ζ] with z hz hne
    exact hval _ hz (D.restrictBlocks_perturbed x u w ζ z) hne
  · let x' := x + a • (intervalCentreEuclideanEquiv D.m D.d D.hm).symm u
    filter_upwards [D.ae_aligned_products_ne t P hP x'] with v hv
    let p := (unitLineCoordinates u hu).symm v
    let ζ : ℂ := a + p.2 * I
    have hζ : ζ.re ∈ Icc l r := by simpa [ζ] using ha
    have he : D.lineParameter x u p.1 ζ = D.planeParameter x' v := D.lineParameter_eq_planeParameter x hu a v
    have hden : D.alignedDenominator t P (D.lineParameter x u p.1 ζ) ≠ 0 := he.symm ▸ hv.1
    change G (D.lineParameter x u p.1 ζ) / D.alignedPoleProduct t P (D.lineParameter x u p.1 ζ) = _
    rw [hval _ (hmem _ _ hζ) (D.restrictBlocks_lineParameter _ _ _ _) hden, he, mul_div_cancel_left₀ _ hv.2]
    rfl

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
