import Langlands.Endoscopy.EllipticSL2.RealCone
import Langlands.Endoscopy.EllipticSL2.RealStability

/-! # The signed cone distribution and real elliptic transfer at the centre -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra ContDiff
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact
set_option autoImplicit false

/-- Integration against a single sheet of the cone in the `matrixCoords` convention. -/
def form {x ε : ℝ} (hx : x ^ 2 = 1) (he : ε ^ 2 = 1) : groupTests →ₗ[ℂ] ℂ where
  toFun f := eval hx he f.val
  map_add' f g := by
    simp only [eval, Submodule.coe_add, Pi.add_apply, smul_add]
    exact integral_add (integrable hx he f) (integrable hx he g)
  map_smul' c f := by
    simp only [eval, Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply]
    simp_rw [smul_comm _ c]
    exact integral_smul c _

/-- The difference with positive antisymmetric coordinate first. -/
def signed {x : ℝ} (hx : x ^ 2 = 1) : groupTests →ₗ[ℂ] ℂ :=
  form hx (by norm_num : (1 : ℝ) ^ 2 = 1) - form hx (by norm_num : (-1 : ℝ) ^ 2 = 1)

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (L : ℂ) (t : ℝˣ)

/-- The constant multiplying `signed` in the ordinary elliptic transfer. -/
def factor : ℂ :=
  normWeight d (t : ℝ) * L * 2 * (Real.sqrt (-d) : ℂ) *
    ((RealPlane.scale μ (negative d) : ℝ) : ℂ) / (dt.real Set.univ : ℂ)

theorem testTransfer_central (f : groupTests) {z : Torus d} (hz : z.val.val.im = 0) :
    (testTransfer μ dt L t f).val z = factor μ dt L t * signed (re_sq hz) f := by
  obtain ⟨F,hF,hc,hg⟩ := exists_extension matrixCoords_proper.continuous f
  change restrict F = f.val at hg
  rw [testTransfer_eq μ dt L t f hF hc hg, transfer, transferPlane, hz,
    integral_eq_sub (negative d).le hF hc]
  congr 1
  change _ = eval _ (by norm_num : (1 : ℝ) ^ 2 = 1) f.val -
    eval _ (by norm_num : (-1 : ℝ) ^ 2 = 1) f.val
  rw [← hg, eval_restrict _ _ d, eval_restrict _ _ d]

variable (a : ℝˣ)

theorem realTransfer_central (f : groupTests) {z : Torus d} (hz : z.val.val.im = 0) :
    (realTransfer a μ dt t f).val z =
      factor μ dt (normWeight d (a : ℝ) * Complex.I) t * signed (re_sq hz) f := by
  rw [realTransfer, realLambda_eq d a, testTransfer_central μ dt _ t f hz]

variable [dt.IsHaarMeasure]

theorem factor_ne_zero (hL : L ≠ 0) : factor μ dt L t ≠ 0 := by
  have hw : normWeight d (t : ℝ) ≠ 0 := by
    intro h
    simpa [h] using normWeight_sq (d := d) t.ne_zero
  have hB := Real.sqrt_pos.mpr (neg_pos.mpr (negative d))
  have hs := RealPlane.scale_pos μ (negative d)
  have hm : 0 < dt.real Set.univ := measureReal_univ_pos
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw hL)
    two_ne_zero) (Complex.ofReal_ne_zero.mpr hB.ne'))
    (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hs.ne')))
    (Complex.ofReal_ne_zero.mpr hm.ne')

theorem real_factor_ne_zero : factor μ dt (realLambda a) t ≠ 0 := by
  apply factor_ne_zero
  intro h
  simpa [h] using realLambda_sq a

include dt in
/-- Prescribe the signed cone values at the two central elements while holding all
regular stable integrals fixed. Only the values of `v` at `1` and `-1` enter. -/
theorem exists_signed_fixed_regular (f₀ : groupTests) (v : ℝ → ℂ) :
    ∃ f, SameRealRegularIntegrals μ f f₀ ∧
      ∀ (z : Torus d) (hz : z.val.val.im = 0), signed (re_sq hz) f = v z.val.val.re := by
  let C := factor μ dt (realLambda 1) 1
  let A := (v 1 + v (-1)) / 2
  let B := (v 1 - v (-1)) / 2
  let G (p : ℝ × ℝ) : ℂ := C * (A + B * p.1)
  let g : torusTests d :=
    ⟨fun z => G (z.val.val.re,z.val.val.im), HasCompactSupport.of_compactSpace _,
      G, contDiff_const.mul (contDiff_const.add (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp contDiff_fst))), rfl⟩
  have he : ∀ z, g.val z⁻¹ = g.val z := by
    intro z
    change G ((z⁻¹).val.val.re,(z⁻¹).val.val.im) = G (z.val.val.re,z.val.val.im)
    rw [torus_inv_val]
    simp only [G, QuadraticAlgebra.re_star, zero_mul, add_zero]
  obtain ⟨f,hf,hg⟩ := (exists_realTransfer_fixed_regular_iff μ 1 dt 1 f₀ g).mpr he
  refine ⟨f,hf,fun z hz => ?_⟩
  apply mul_left_cancel₀ (show C ≠ 0 from real_factor_ne_zero μ dt 1 1)
  rw [show C * signed (re_sq hz) f = (realTransfer 1 μ dt 1 f).val z from
    (testTransfer_central μ dt _ _ _ hz).symm, hg]
  change G (z.val.val.re, z.val.val.im) = _
  rcases sq_eq_one_iff.mp (re_sq hz) with h | h <;>
    simp only [G, h, A, B, Complex.ofReal_one, Complex.ofReal_neg] <;> ring

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
