import Langlands.Endoscopy.EllipticSL2.RealConeOrbit
import Langlands.Endoscopy.EllipticSL2.RealConeStable

/-! # Conjugation invariance and reflection of the two real cone integrals -/

noncomputable section
open scoped MatrixGroups ContDiff QuadraticAlgebra Topology
open MeasureTheory Filter

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets
attribute [local instance high] torusTopology orbitMeasurable
attribute [local instance] torus_isTopologicalGroup torus_compact torus_t2 sl2_locallyCompact orbitBorel
set_option autoImplicit false

private def unpack (p : (ℝ × ℝ) × (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1.1 + p.2.1, p.2.2 + p.1.2; p.2.2 - p.1.2, p.1.1 - p.2.1]

private lemma unpack_coords (δ : SL(2, ℝ)) : unpack (matrixCoords δ) = δ.val := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unpack, matrixCoords] <;> ring

private def conjCoords (g : SL(2, ℝ)) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
  let m := (g⁻¹).val * unpack p * g.val
  (((m 0 0 + m 1 1) / 2, (m 0 1 - m 1 0) / 2),
   ((m 0 0 - m 1 1) / 2, (m 0 1 + m 1 0) / 2))

private lemma conjCoords_smooth (g : SL(2, ℝ)) : ContDiff ℝ ∞ (conjCoords g) := by
  have h (i j : Fin 2) : ContDiff ℝ ∞ (fun p => ((g⁻¹).val * unpack p * g.val) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [unpack]
    fun_prop
  unfold conjCoords
  dsimp only
  exact (((h 0 0).add (h 1 1) |>.div_const 2).prodMk
      (((h 0 1).sub (h 1 0)).div_const 2)).prodMk
    ((((h 0 0).sub (h 1 1)).div_const 2).prodMk (((h 0 1).add (h 1 0)).div_const 2))

/-- Pull back a smooth compactly supported test by `δ ↦ g⁻¹ δ g`. -/
def realConjugation (g : SL(2, ℝ)) : Module.End ℂ groupTests where
  toFun f := ⟨fun δ => f.val (g⁻¹ * δ * g),
    f.property.1.comp_homeomorph ((Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)), by
      obtain ⟨F, hF, he⟩ := f.property.2
      refine ⟨F ∘ conjCoords g, hF.comp (conjCoords_smooth g), ?_⟩
      rw [← he]
      funext δ
      change F (conjCoords g (matrixCoords δ)) = F (matrixCoords (g⁻¹ * δ * g))
      rw [conjCoords, unpack_coords]
      rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realConjugation_apply (g : SL(2, ℝ)) (f : groupTests) (δ : SL(2, ℝ)) :
    (realConjugation g f).val δ = f.val (g⁻¹ * δ * g) := rfl

section
variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]

theorem groupOrbit_realConjugation (g : SL(2, ℝ)) (f : groupTests) (δ : SL(2, ℝ)) :
    groupOrbit μ (realConjugation g f).val δ = groupOrbit μ f.val δ := by
  have := sl2_rightInvariant μ
  simpa only [groupOrbit, realConjugation_apply, mul_inv_rev, mul_assoc] using
    integral_mul_right_eq_self (μ := μ) (fun x => f.val (x⁻¹ * δ * x)) g

namespace RealSheets.Cone
variable {d : ℝ} [Fact (¬ IsSquare d)] {z₀ : Torus d} {ε : ℝ}

theorem form_eq_of_germ (he : ε ^ 2 = 1) (hz : z₀.val.val.im = 0) {f k : groupTests}
    (h : ∀ᶠ z in 𝓝[{z : Torus d | 0 < ε * z.val.val.im}] z₀,
      groupOrbit μ f.val (embed d z) = groupOrbit μ k.val (embed d z)) :
    form (re_sq hz) he f = form (re_sq hz) he k := by
  have := side_neBot he hz
  have hs : (RealPlane.scale μ (negative d) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (RealPlane.scale_pos μ (negative d)).ne'
  apply smul_right_injective ℂ hs
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_groupOrbit he μ f hz)
    (tendsto_groupOrbit he μ k hz) ?_
  filter_upwards [h] with z hzk
  rw [hzk]

include μ in
private theorem form_reflect_pos (hz : z₀.val.val.im = 0) (f : groupTests) :
    form (re_sq hz) (by norm_num : (1 : ℝ) ^ 2 = 1) (realReflection f) =
    form (re_sq hz) (by norm_num : (-1 : ℝ) ^ 2 = 1) f := by
  have he : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hn := side_neBot he hz
  have hp := tendsto_groupOrbit he μ (realReflection f) hz
  simp only [one_mul] at hn hp
  have hs : (RealPlane.scale μ (negative d) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (RealPlane.scale_pos μ (negative d)).ne'
  apply smul_right_injective ℂ hs
  refine tendsto_nhds_unique_of_eventuallyEq hp (tendsto_scaled μ f hz) ?_
  filter_upwards with z
  exact congrArg (fun c : ℂ => |z.val.val.im| • c) (groupOrbit_dilate μ (-1) f.val (embed d z))

end RealSheets.Cone
end

namespace RealSheets.Cone
variable {x ε : ℝ} (hx : x ^ 2 = 1) (he : ε ^ 2 = 1)

private theorem endpoint (hx : x ^ 2 = 1) [Fact (¬ IsSquare (-1 : ℝ))] :
    ∃ z : Torus (-1 : ℝ), z.val.val.im = 0 ∧ z.val.val.re = x := by
  have hw : (⟨x, 0⟩ : Extension (-1 : ℝ)) ≠ 0 := by
    intro e
    have : x = 0 := congrArg QuadraticAlgebra.re e
    simp [this] at hx
  refine ⟨⟨Units.mk0 _ hw, ?_⟩, rfl, rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  rw [Units.coe_map, Units.val_mk0, LocalClassField.algebra_norm_quadraticAlgebra]
  simp [hx]

local instance : MeasurableSpace (SL(2, ℝ)) := borel _
local instance : BorelSpace (SL(2, ℝ)) := ⟨rfl⟩

theorem form_conj (g : SL(2, ℝ)) (f : groupTests) :
    form hx he (realConjugation g f) = form hx he f := by
  have : Fact (¬ IsSquare (-1 : ℝ)) := ⟨by rw [Real.isSquare_iff]; norm_num⟩
  obtain ⟨z, hz, rfl⟩ := endpoint hx
  exact form_eq_of_germ Measure.haar he hz (.of_forall fun w =>
    groupOrbit_realConjugation Measure.haar g f (embed _ w))

theorem form_reflection (f : groupTests) :
    form hx he (realReflection f) = form hx (show (-ε) ^ 2 = 1 by simpa using he) f := by
  have : Fact (¬ IsSquare (-1 : ℝ)) := ⟨by rw [Real.isSquare_iff]; norm_num⟩
  obtain ⟨z, hz, rfl⟩ := endpoint hx
  rcases sq_eq_one_iff.mp he with rfl | rfl
  · exact form_reflect_pos Measure.haar hz f
  · simp only [neg_neg]
    simpa only [realReflection_involutive f] using
      (form_reflect_pos Measure.haar hz (realReflection f)).symm

theorem form_eq_of_eqOn {f k : groupTests}
    (h : Set.EqOn f.val k.val {δ | IsConj (jordan hx ε) δ}) :
    form hx he f = form hx he k := by
  apply integral_congr_ae
  filter_upwards [ae_isConj hx he] with y hy
  exact congrArg (fun c : ℂ => (radius y)⁻¹ • c) (h hy)

end RealSheets.Cone
end Langlands.Endoscopy.EllipticSL2
