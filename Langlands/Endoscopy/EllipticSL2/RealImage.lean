import Langlands.Endoscopy.EllipticSL2.RealNormalizedTransfer
import Langlands.Endoscopy.EllipticSL2.RealPrimitive

/-! # Image of real transfer for the elliptic torus in SL₂ -/

noncomputable section

open scoped MatrixGroups ContDiff QuadraticAlgebra Real
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

variable {d : ℝ} [Fact (¬ IsSquare d)]

/-- Smooth torus tests fixed by the nontrivial automorphism of the elliptic datum. -/
def realEvenTests (d : ℝ) : Submodule ℂ (torusTests d) where
  carrier := {g | ∀ z, g.val z⁻¹ = g.val z}
  zero_mem' _ := rfl
  add_mem' hf hg z := congrArg₂ (· + ·) (hf z) (hg z)
  smul_mem' c _ hf z := congrArg (c • ·) (hf z)

theorem exists_scaled_extension (g : torusTests d) :
    ∃ H : ℝ × ℝ → ℂ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ z : Torus d, H (z.val.val.re, Real.sqrt (-d) * z.val.val.im) = g.val z := by
  let B := Real.sqrt (-d)
  have hB : 0 < B := Real.sqrt_pos.mpr (neg_pos.mpr (negative d))
  let e := fun z : Torus d => (z.val.val.re, B * z.val.val.im)
  have he : Continuous e := (coords_continuous d).fst.prodMk
    (continuous_const.mul (coords_continuous d).snd)
  have hg : g.val ∈ tests e := by
    obtain ⟨G,hG,h⟩ := g.property.2
    refine ⟨g.property.1, fun p => G (p.1,p.2 / B),
      hG.comp (contDiff_fst.prodMk (contDiff_snd.div_const B)), ?_⟩
    funext z
    change G (_,B * _ / B) = _
    rw [mul_div_cancel_left₀ _ hB.ne']
    exact congrFun h z
  obtain ⟨H,hH,hK,hE⟩ := exists_extension he ⟨g.val,hg⟩
  exact ⟨H,hH,hK,congrFun hE⟩

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)]
  (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d))
  [dt.IsHaarMeasure] (t : ℝˣ)

/-- The image for this one elliptic datum, including the values at both central elements. -/
theorem mem_range_realTransfer (g : torusTests d) :
    g ∈ LinearMap.range (realTransfer a μ dt t) ↔ ∀ z, g.val z⁻¹ = g.val z := by
  constructor
  · rintro ⟨f,rfl⟩
    exact realTransfer_inv a μ dt t f
  intro hg
  obtain ⟨H,hH,hK,hE⟩ := exists_scaled_extension g
  obtain ⟨F,hF,hc,ht⟩ := exists_transverse hH hK
  let f : groupTests := ⟨restrict F,restrict_compact hc,F,hF,rfl⟩
  let C : ℂ := normWeight d (t : ℝ) * realLambda a * 2 * (Real.sqrt (-d) : ℂ) *
    ((RealPlane.scale μ (negative d) : ℝ) : ℂ) / (dt.real Set.univ : ℂ) * (-4 * (π : ℂ))
  have hC : C ≠ 0 := by
    have hw : normWeight d (t : ℝ) ≠ 0 := by
      intro h
      simpa [h] using normWeight_sq (d := d) t.ne_zero
    have hl : realLambda a ≠ 0 := by
      intro h
      simpa [h] using realLambda_sq a
    have hB := Real.sqrt_pos.mpr (neg_pos.mpr (negative d))
    have hs := RealPlane.scale_pos μ (negative d)
    have hm : 0 < dt.real Set.univ := measureReal_univ_pos
    unfold C
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hw hl) two_ne_zero) (Complex.ofReal_ne_zero.mpr hB.ne'))
      (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hs.ne')))
      (Complex.ofReal_ne_zero.mpr hm.ne'))
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hf : realTransfer a μ dt t f = C • g := by
    apply Subtype.ext
    refine eq_of_eqOn_regular (test_continuous (coords_continuous d) _)
      (test_continuous (coords_continuous d) _) fun z hz => ?_
    have hi := hE z⁻¹
    rw [torus_inv_val, hg] at hi
    simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero, mul_neg] at hi
    rw [realTransfer, testTransfer_eq μ dt _ _ f hF hc rfl, transfer, transferPlane,
      ht.integral_eq (negative d) hz hH hK hF _, hE z, hi]
    change _ = C * g.val z
    unfold C
    ring
  exact ⟨C⁻¹ • f, by rw [map_smul, hf, inv_smul_smul₀ hC]⟩

theorem range_realTransfer : LinearMap.range (realTransfer a μ dt t) = realEvenTests d :=
  Submodule.ext (mem_range_realTransfer a μ dt t)

end Langlands.Endoscopy.EllipticSL2
