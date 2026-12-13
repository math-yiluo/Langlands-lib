import Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedReductionStatement
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.ZeroReductive

/-! # Temperedness by reduction to an elliptic regular element -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup
open scoped ENNReal NNReal ContDiff Manifold

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private theorem continuous_real_test (hI : R.IsInnerType) {f : R.zeroGroup → ℝ}
    (hf : R.IsSmoothOnZeroGroup (fun x => (f x : ℂ))) : Continuous f := by
  let S := R.zeroReductive hI
  let : ChartedSpace S.lieAlgebra R.zeroGroup := S.expChartedSpace
  have h : ContMDiff 𝓘(ℝ, S.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) := fun g =>
    S.contMDiffAt_iff_contDiffAt_mul_exp.mpr (hf g)
  exact Complex.continuous_re.comp h.continuous

private theorem elliptic_conjugation_bound (hE : EllipticOrbitalWeightStatement R)
    (hI : R.IsInnerType) (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (t : R.zeroGroup) (ht : R.IsEllipticRegular (t : G)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ φ : R.zeroGroup → ℂ, R.schwartzSpace d φ →
      ∫⁻ m, ‖φ (m⁻¹ * t * m)‖ₑ ∂μ ≤ B * schwartzDerivativeSeminorm d [] [] r φ := by
  obtain ⟨r, hr, hw, -⟩ := (hE hI d μ inferInstance).1
  let w := fun x : R.zeroGroup => sphericalXi d (x : G) * (1 + R.cartanLength (x : G)) ^ (-r)
  let W := fun m => ENNReal.ofReal (w (m⁻¹ * t * m))
  have hi : Integrable (fun m => w (m⁻¹ * t * m)) μ := hw t ht
  have hB : (∫⁻ m, W m ∂μ) ≠ ⊤ := by
    apply (lt_of_le_of_lt (lintegral_mono (fun _ => Real.ofReal_le_enorm _)) hi.2).ne
  refine ⟨r, hr, _, hB, fun φ hφ => ?_⟩
  let D := schwartzDerivativeSeminorm d [] [] r φ
  have hD : D ≠ ⊤ := (hφ.2 [] [] r hr).ne
  have hpt (x : R.zeroGroup) : ‖φ x‖ ≤ D.toReal * w x :=
    HarishChandraSchwartz.norm_le_of_nu (Ξ := fun y : R.zeroGroup => sphericalXi d (y : G))
      (σ := fun y : R.zeroGroup => R.cartanLength (y : G)) (r := r) (f := φ)
      (fun _ => sphericalXi_pos d _) (fun _ => R.cartanLength_nonneg _) hD x
  rw [mul_comm, ← lintegral_const_mul' D W hD]
  apply lintegral_mono
  intro m
  change ‖φ (m⁻¹ * t * m)‖ₑ ≤ D * W m
  rw [← ofReal_norm]
  have h := ENNReal.ofReal_le_ofReal (hpt (m⁻¹ * t * m))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD] at h
  exact h

/-- The order-zero seminorm provided by the elliptic weight estimate is controlled
by the constant term continuity bound for empty derivative words. -/
theorem regularOrbitalIntegralTemperedReduction (R : RealReductiveGroup A G) :
    RegularOrbitalIntegralTemperedReductionStatement R := by
  intro hO hC hE hI d μ hμ γ hr
  obtain ⟨P, t, Y, hL, ht, hP⟩ := hO hI γ hr
  obtain ⟨dL⟩ := P.leviGroup.nonempty_iwasawaCoordinates
  have := P.leviGroup.locallyCompactSpace_zeroGroup
  let μL : Measure P.leviGroup.zeroGroup := Measure.haar
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  have : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  have : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let μN : Measure P.nilradicalSubgroup := Measure.haar
  obtain ⟨r, hr', B, hB, hbound⟩ := elliptic_conjugation_bound (hE P) hL dL μL t ht
  have hCT := hC A G R P d dL μN
  obtain ⟨C, n, left, right, s, hC'⟩ := hCT.2.2 0 Fin.elim0 [] [] r hr'
  refine ⟨n, left, right, s, fun measures => ?_⟩
  obtain ⟨c, -, hc, heq⟩ := hP μ hμ measures μL inferInstance μN inferInstance
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hB) (ENNReal.coe_ne_top (r := C))
  refine ⟨(c * B * (C : ℝ≥0∞)).toNNReal, fun f hf hfs hfd => ?_⟩
  let F := fun x => (f x : ℂ)
  let φ := fun m => P.constantTerm μN (R.conjugationAverage F)
    (P.leviZeroToSlice m * P.splitZeroExp Y)
  have hφ : P.leviGroup.schwartzSpace dL φ := by
    simpa only [iteratedFDeriv_zero_apply] using hCT.2.1 F hfd 0 Fin.elim0 Y
  have hD : schwartzDerivativeSeminorm dL [] [] r φ ≤
      (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) F := by
    have hl := hC' F hfd Y
    simp only [iteratedFDeriv_zero_apply] at hl
    refine le_trans (le_mul_of_one_le_left' ?_) hl
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.one_le_rpow
      (le_add_of_nonneg_right (R.cartanLength_nonneg _)) hr')
  rw [heq f hf (continuous_real_test hI hfd.1) hfs, ENNReal.coe_toNNReal hfin,
    mul_assoc (c * B), mul_assoc c]
  exact mul_le_mul' le_rfl (le_trans (hbound φ hφ) (mul_le_mul' le_rfl hD))

end Langlands.RealReductive
