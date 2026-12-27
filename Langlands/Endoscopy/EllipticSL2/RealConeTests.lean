import Langlands.Endoscopy.EllipticSL2.RealConeTransfer
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Independent smooth tests for the four real cones -/

noncomputable section
open scoped MatrixGroups ContDiff Topology
open MeasureTheory
namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
set_option autoImplicit false

private abbrev Ambient := (ℝ × ℝ) × (ℝ × ℝ)

private lemma eq_of_pos {x y : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (h : 0 < x * y) :
    y = x := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hy with rfl | rfl <;> norm_num at *

/-- The sign of the half-trace selects the endpoint, and that of the
antisymmetric coordinate separates the two cones away from their vertex. -/
theorem exists_isolating {x ε : ℝ} (hx : x ^ 2 = 1) (he : ε ^ 2 = 1) :
    ∃ f : groupTests, form hx he f = 1 ∧
      ∀ {u η : ℝ} (hu : u ^ 2 = 1) (hη : η ^ 2 = 1), (u ≠ x ∨ η ≠ ε) → form hu hη f = 0 := by
  let U := {p : Ambient | 0 < x * p.1.1 ∧ 0 < ε * p.1.2}
  have hU : U ∈ 𝓝 ((x, ε), (1, 0)) := by
    apply IsOpen.mem_nhds ((isOpen_lt continuous_const
      (continuous_const.mul continuous_fst.fst)).inter (isOpen_lt continuous_const
      (continuous_const.mul continuous_fst.snd)))
    change 0 < x * x ∧ 0 < ε * ε
    rw [← sq, ← sq, hx, he]
    exact ⟨zero_lt_one, zero_lt_one⟩
  obtain ⟨φ,hs,hc,hd,hn,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  let F (p : Ambient) : ℂ := ((ε * p.1.2 * φ p : ℝ) : ℂ)
  have hF : ContDiff ℝ ∞ F :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst.snd).mul hd)
  have hK : HasCompactSupport F := by
    refine HasCompactSupport.intro hc fun p hp => ?_
    simp [F, image_eq_zero_of_notMem_tsupport hp]
  let g : groupTests := ⟨restrict F,restrict_compact hK,F,hF,rfl⟩
  let q (y : ℝ × ℝ) := φ ((x, ε * radius y), y)
  have hq : Continuous q := by
    have hr : Continuous radius := by unfold radius; fun_prop
    exact hd.continuous.comp
      ((continuous_const.prodMk (continuous_const.mul hr)).prodMk continuous_id)
  have hqc : HasCompactSupport q := by
    apply HasCompactSupport.intro (hc.image continuous_snd)
    intro y hy
    change φ ((x, ε * radius y), y) = 0
    exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨((x,ε * radius y),y), h, rfl⟩
  have hq1 : q (1, 0) = 1 := by simpa [q, radius] using h1
  have hpos : 0 < ∫ y, q y :=
    integral_pos_of_integrable_nonneg_nonzero hq (hq.integrable_of_hasCompactSupport hqc)
      (fun y => (hn ⟨_,rfl⟩).1) (ne_zero_of_eq_one hq1)
  have hg : form hx he g = ((∫ y, q y : ℝ) : ℂ) := by
    change (∫ y, (radius y)⁻¹ • F (matrixCoords (point hx he y))) = _
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ × ℝ)] with y hy
    have hr : radius y ≠ 0 := by
      apply ne_of_gt
      apply Real.sqrt_pos.mpr
      by_contra! h
      exact hy (Prod.ext (by nlinarith [sq_nonneg y.2] : y.1 = 0)
        (by nlinarith [sq_nonneg y.1] : y.2 = 0))
    rw [coords]
    change (radius y)⁻¹ • ((ε * (ε * radius y) * q y : ℝ) : ℂ) = _
    rw [← mul_assoc ε, ← sq, he, one_mul, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel_left₀ hr]
  have hne : form hx he g ≠ 0 := by rw [hg]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨(form hx he g)⁻¹ • g, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne], ?_⟩
  intro u η hu hη h
  rw [map_smul]
  suffices form hu hη g = 0 by rw [this, smul_zero]
  change (∫ y, (radius y)⁻¹ • F (matrixCoords (point hu hη y))) = 0
  apply integral_eq_zero_of_ae
  filter_upwards with y
  have hout : ((u, η * radius y), y) ∉ tsupport φ := by
    intro hm
    obtain ⟨hx',he'⟩ := hs hm
    change 0 < ε * (η * radius y) at he'
    rw [← mul_assoc] at he'
    have hp := pos_of_mul_pos_left he' (show 0 ≤ radius y from Real.sqrt_nonneg _)
    exact h.elim (fun h => h (eq_of_pos hx hu hx')) (fun h => h (eq_of_pos he hη hp))
  simp [coords, F, image_eq_zero_of_notMem_tsupport hout]

/-- Coordinates of a cone, in the order half-trace and sign. -/
abbrev Index := {x : ℝ // x ^ 2 = 1} × {ε : ℝ // ε ^ 2 = 1}

/-- The four unnormalized cone values of one group test. -/
def values : groupTests →ₗ[ℂ] (Index → ℂ) :=
  LinearMap.pi fun i => form i.1.property i.2.property

theorem values_surjective : Function.Surjective values := by
  classical
  have hf : Finite {x : ℝ // x ^ 2 = 1} := Set.finite_coe_iff.mpr
    ((Set.finite_singleton (1 : ℝ)).insert (-1) |>.subset (by
      intro x hx
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using sq_eq_one_iff.mp hx))
  let _ := Fintype.ofFinite Index
  have hi (i : Index) := exists_isolating i.1.property i.2.property
  choose g hg hzero using hi
  intro v
  refine ⟨∑ i, v i • g i, ?_⟩
  ext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, Pi.smul_apply]
    change v j • form j.1.property j.2.property (g j) = _
    rw [hg, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [map_smul, Pi.smul_apply]
    change v i • form j.1.property j.2.property (g i) = _
    rw [hzero i j.1.property j.2.property, smul_zero]
    by_contra! h
    exact hij (Prod.ext (Subtype.ext h.1.symm) (Subtype.ext h.2.symm))
  · simp

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
