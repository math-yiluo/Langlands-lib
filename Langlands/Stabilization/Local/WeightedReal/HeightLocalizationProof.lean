import Langlands.Stabilization.Local.WeightedReal.HeightLocalization
import Langlands.Stabilization.Local.WeightedReal.HeightFourierProof
import Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof
import Langlands.Analysis.CompactWeightedTestPullback
import Langlands.Analysis.LocalizedDistributionPointMass
import Langlands.Representation.Archimedean.HarishChandraDistributionUniqueness

/-! # Height localization from spectral translations -/

noncomputable section

open Langlands.Analysis Langlands.Archimedean Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Manifold RealInnerProductSpace SchwartzMap FourierTransform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Local.WeightedReal

section Pullback

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {H : M → B}
  (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ H)

local notation "Test" => ManifoldTestFunction 𝓘(ℝ, E) M
local notation "BT" => 𝓓((⊤ : Opens B), ℂ)

/-- Pullback in centered coordinates with fixed weight `f`. -/
private def centeredPullback (z : B) (f : Test) : BT →ₗ[ℂ] Test where
  toFun g := ⟨fun y => f.val y * g (H y - z),
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (f.contMDiff.prodMk_space
      (g.contDiff.contMDiff.comp (((contDiff_id.sub (contDiff_const (c := z))).contMDiff).comp hH))),
    f.hasCompactSupport.mul_right⟩
  map_add' g g' := Subtype.ext (funext fun y => mul_add (f.val y) (g (H y - z)) (g' (H y - z)))
  map_smul' c g := Subtype.ext (funext fun y => mul_left_comm (f.val y) c (g (H y - z)))

private theorem continuous_centeredPullback (z : B) (x : M) (f : Test)
    (hf : tsupport f.val ⊆ (extChartAt 𝓘(ℝ, E) x).source) :
    letI := testTopology E M
    Continuous (centeredPullback hH z f) := by
  let := testTopology E M
  have := testTopology_addGroup E (X := M)
  have := testTopology_smul E (X := M)
  have := testTopology_locallyConvex E (X := M)
  let e := extChartAt 𝓘(ℝ, E) x
  let Ω := ManifoldTestFunction.openChartTarget 𝓘(ℝ, E) x
  let K : Compacts E := ⟨e '' tsupport f.val,
    f.hasCompactSupport.isCompact.image_of_continuousOn ((continuousOn_extChartAt x).mono hf)⟩
  have hK : (K : Set E) ⊆ Ω := image_subset_iff.mpr fun _ hy => e.map_source (hf hy)
  have hback : tsupport f.val ⊆ e.symm '' (K : Set E) := fun y hy =>
    ⟨e y, mem_image_of_mem e hy, e.left_inv (hf hy)⟩
  let w := ManifoldTestFunction.toChartTest 𝓘(ℝ, E) x K hK f hback
  have hw : ManifoldTestFunction.ofChartTest 𝓘(ℝ, E) x K hK w = f :=
    ManifoldTestFunction.ofChartTest_toChartTest 𝓘(ℝ, E) x K hK f hback
  let v := fun y => H (e.symm y) - z
  have hv : ContDiffOn ℝ ∞ v (Ω : Set E) :=
    (hH.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn.sub contDiffOn_const
  obtain ⟨a, -, ha, -, hav⟩ := exists_contDiff_cutoff_smul Ω.isOpen K.isCompact hK hv
  let i := ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, E) x
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro L hL
  let P := compactWeightedTestPullback K L (fun y => a y • v y) w hav w.contDiff w.tsupport_subset
  have he : centeredPullback hH z f ∘ (TestFunction.ofSupportedIn hL : 𝓓_{L}(B, ℂ) → BT) =
      i ∘ TestFunction.ofSupportedIn hK ∘ P := by
    funext g
    apply Subtype.ext
    funext y
    change f.val y * g (H y - z) = (i (TestFunction.ofSupportedIn hK (P g))).val y
    rw [← hw, ManifoldTestFunction.ofChartTest_apply,
      ManifoldTestFunction.ofOpenChartTest_ofSupportedIn, ManifoldTestFunction.ofChartTest_apply]
    change e.source.indicator (w ∘ e) y * g (H y - z) = e.source.indicator (P g ∘ e) y
    by_cases hy : y ∈ e.source
    · simp only [indicator_of_mem hy, comp_apply, P, compactWeightedTestPullback_apply]
      by_cases hk : e y ∈ K
      · have hay : a (e y) = 1 := ha hk
        have hvy : v (e y) = H y - z := by simp only [v, e.left_inv hy]
        rw [hay, one_smul, hvy]
      · rw [show w (e y) = 0 from w.zero_on_compl hk, zero_mul, zero_mul]
    · simp only [indicator_of_notMem hy, zero_mul]
  rw [he]
  exact (continuous_extend_chart E x).comp ((TestFunction.continuous_ofSupportedIn hK).comp
    P.continuous)

private def smoothHeightMul (b : B → ℂ) (hb : ContDiff ℝ ∞ b) : Module.End ℂ Test where
  toFun f := ⟨fun y => b (H y) * f.val y,
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((hb.contMDiff.comp hH).prodMk_space f.contMDiff),
    HasCompactSupport.mul_left (f := b ∘ H) f.hasCompactSupport⟩
  map_add' f g := Subtype.ext (funext fun y => mul_add (b (H y)) (f.val y) (g.val y))
  map_smul' c f := Subtype.ext (funext fun y => mul_left_comm (b (H y)) c (f.val y))

private theorem planeWave_center (ξ : B →L[ℝ] ℝ) (z t : B) :
    planeWave ξ z * planeWave ξ (t - z) = planeWave ξ t := by
  unfold planeWave
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← map_add, add_sub_cancel]

variable [FiniteDimensional ℝ B]

private theorem local_multiplier (z : B) (x : M) (f : Test)
    (hf : tsupport f.val ⊆ (extChartAt 𝓘(ℝ, E) x).source) (ℓ : Test →ₗ[ℂ] ℂ)
    (hℓ : letI := testTopology E M; Continuous ℓ)
    (heig : ∀ (ξ : B →L[ℝ] ℝ) (f g : Test), (∀ y, g.val y = planeWave ξ (H y) * f.val y) →
      ℓ g = planeWave ξ z * ℓ f) (b : B → ℂ) (hb : ContDiff ℝ ∞ b) :
    ℓ (smoothHeightMul hH b hb f) = b z * ℓ f := by
  let := testTopology E M
  let T : BT →L[ℂ] ℂ := ⟨ℓ.comp (centeredPullback hH z f),
    hℓ.comp (continuous_centeredPullback hH z x f hf)⟩
  obtain ⟨a, ha⟩ := exists_height_cutoff_on B (A := B)
    ((f.hasCompactSupport.isCompact.image (hH.continuous.sub (show Continuous (fun _ : M => z) from continuous_const))).insert 0)
  let K : Compacts B := ⟨tsupport a.val, a.hasCompactSupport.isCompact⟩
  let χ : 𝓓_{K}(B, ℂ) := ContDiffMapSupportedIn.of_support_subset
    (contMDiff_iff_contDiff.mp a.contMDiff) (subset_tsupport _)
  have hχ (y : M) : f.val y * χ (H y - z) = f.val y := by
    by_cases hy : y ∈ tsupport f.val
    · have he : χ (H y - z) = 1 := ha _ (Or.inr ⟨y, hy, rfl⟩)
      rw [he, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have heval (ξ : B →L[ℝ] ℝ) : compactPlaneWaveEvaluation (subset_univ _) T χ ξ = ℓ f := by
    let g := centeredPullback hH z f (TestFunction.ofSupportedIn (subset_univ _)
      (fixedSupportPlaneWaveTest ξ χ))
    change ℓ g = ℓ f
    apply mul_left_cancel₀ (show planeWave ξ z ≠ 0 from Complex.exp_ne_zero _)
    rw [← smul_eq_mul, ← map_smul]
    apply heig
    intro y
    change planeWave ξ z * (f.val y * (planeWave ξ (H y - z) * χ (H y - z))) = _
    rw [mul_left_comm (f.val y), hχ, ← mul_assoc, planeWave_center]
  let F : 𝓢(B, ℂ) := (a.hasCompactSupport.mul_right (f' := fun t => b (t + z))).toSchwartzMap
    ((contMDiff_iff_contDiff.mp a.contMDiff).mul (hb.comp (contDiff_id.add contDiff_const)))
  have h0 : F 0 = b z := by
    change a.val 0 * b (0 + z) = _
    rw [ha _ (mem_insert _ _), one_mul, zero_add]
  have h := compactLocalizedDistribution_eq_apply_zero_of_planeWave T χ (ℓ f) heval F
  change ℓ (centeredPullback hH z f (TestFunction.ofSupportedIn (subset_univ _)
    (compactSchwartzTestMultiplier χ F))) = F 0 * ℓ f at h
  rw [h0] at h
  refine Eq.trans (congrArg ℓ ?_) h
  apply Subtype.ext
  funext y
  change b (H y) * f.val y = f.val y * compactSchwartzTestMultiplier χ F (H y - z)
  rw [compactSchwartzTestMultiplier_apply, ← mul_assoc, hχ]
  change _ = f.val y * (χ (H y - z) * b (H y - z + z))
  rw [← mul_assoc, hχ, sub_add_cancel, mul_comm]

variable [SecondCountableTopology M]

private theorem global_multiplier (z : B) (ℓ : Test →ₗ[ℂ] ℂ)
    (hℓ : letI := testTopology E M; Continuous ℓ)
    (heig : ∀ (ξ : B →L[ℝ] ℝ) (f g : Test), (∀ y, g.val y = planeWave ξ (H y) * f.val y) →
      ℓ g = planeWave ξ z * ℓ f) (b : B → ℂ) (hb : ContDiff ℝ ∞ b) (f : Test) :
    ℓ (smoothHeightMul hH b hb f) = b z * ℓ f := by
  let D := ℓ.comp (smoothHeightMul hH b hb) - (b z) • ℓ
  have hD : ManifoldDistributionIsLocallyVanishingOn 𝓘(ℝ, E) D univ := by
    intro x _
    refine ⟨⟨_, isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x⟩, mem_extChartAt_source x, ?_⟩
    intro g hg
    exact sub_eq_zero.mpr (local_multiplier hH z x g hg ℓ hℓ heig b hb)
  exact sub_eq_zero.mp (hD.isVanishingOn 𝓘(ℝ, E) f (subset_univ _))

end Pullback

section Coefficients

variable {E M A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : M → B} {p : A → B}

local notation "Test" => ManifoldTestFunction 𝓘(ℝ, E) M

private def heightForm (J : Test →ₗ[ℂ] 𝓢(A, ℂ)) (X : A) : Test →ₗ[ℂ] ℂ where
  toFun f := heightCoefficient (J f) X
  map_add' f g := by
    change SchwartzMap.fourierTransformCLM ℂ (J (f + g)) X = _
    rw [map_add, map_add]
    rfl
  map_smul' c f := by
    change SchwartzMap.fourierTransformCLM ℂ (J (c • f)) X = _
    rw [map_smul, map_smul]
    rfl

private theorem heightForm_eigen {J : Test →ₗ[ℂ] 𝓢(A, ℂ)} (hJ : HeightModulation E H p J)
    (X : A) (ξ : B →L[ℝ] ℝ) (f g : Test) (hg : ∀ y, g.val y = planeWave ξ (H y) * f.val y) :
    heightForm J X g = planeWave ξ (p X) * heightForm J X f := by
  obtain ⟨u, c, hc, h⟩ := hJ ξ
  change heightCoefficient (J g) X = planeWave ξ (p X) * heightCoefficient (J f) X
  rw [show (J g : A → ℂ) = fun v => c * J f (v + u) from funext (h f g hg),
    ← hc, mul_assoc, ← heightCoefficient_add]
  unfold heightCoefficient
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul _ _

end Coefficients

/-- Spectral covariance on the full smooth test space implies height localization,
projected support and unique continuous extension. -/
theorem heightLocalization
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (H : M → B) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ H) :
    HeightLocalizationStatement E M A B H hH := by
  let := testTopology E M
  let := almostCompactTopology E B H
  intro p hp J hJ hc
  have hm (b : B → ℂ) (hb : ContDiff ℝ ∞ b) (f : ManifoldTestFunction 𝓘(ℝ, E) M) (X : A) :
      heightForm J X (smoothHeightMul hH b hb f) = b (p X) * heightForm J X f :=
    global_multiplier hH (p X) (heightForm J X) (hc X) (heightForm_eigen hJ X) b hb f
  have hcut (f : ManifoldTestFunction 𝓘(ℝ, E) M) (b : ManifoldTestFunction 𝓘(ℝ, B) B)
      (X : A) : heightForm J X (multiplyByCutoff E B hH b f) = b.val (p X) * heightForm J X f :=
    hm b.val (contMDiff_iff_contDiff.mp b.contMDiff) f X
  refine ⟨hcut, ?_, fun f => ⟨𝓕 (J f), fun X => rfl⟩, ?_, ?_⟩
  · intro f g b hb hg X
    rw [show g = smoothHeightMul hH b hb f from Subtype.ext (funext hg)]
    exact hm b hb f X
  · intro f
    have hS : IsClosed (H '' tsupport f.val) :=
      (f.hasCompactSupport.isCompact.image hH.continuous).isClosed
    change tsupport (heightCoefficient (J f)) ⊆ p ⁻¹' (H '' tsupport f.val)
    refine closure_minimal ?_ (hS.preimage hp)
    intro X hX
    by_contra hz
    obtain ⟨a, ha, -, hs, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      hS.isOpen_compl (isClosed_singleton (x := p X)) (singleton_subset_iff.mpr hz)
    let b : B → ℂ := fun t => (a t : ℂ)
    have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp ha
    have hzero : smoothHeightMul hH b hb f = 0 := by
      apply Subtype.ext
      funext y
      change (a (H y) : ℂ) * f.val y = 0
      by_cases hy : y ∈ tsupport f.val
      · have ha0 : a (H y) = 0 := notMem_support.mp (by
          rw [hs]
          exact not_not.mpr (mem_image_of_mem H hy))
        rw [ha0, Complex.ofReal_zero, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    have hbx : b (p X) = 1 := by
      change (a (p X) : ℂ) = 1
      rw [(hone _).mp (mem_singleton _), Complex.ofReal_one]
    have hx := hm b hb f X
    rw [hzero, map_zero, hbx, one_mul] at hx
    exact hX hx.symm
  · intro X
    have hce := cutoffExtension E M B B H hH
    obtain ⟨a, ha⟩ := exists_height_cutoff_on B (A := B) (isCompact_singleton (x := p X))
    have hfix : (heightForm J X).comp (multiplyByCutoff E B hH a) = heightForm J X := by
      apply LinearMap.ext
      intro f
      rw [LinearMap.comp_apply, hcut, ha _ (mem_singleton _), one_mul]
    obtain ⟨L, ⟨hL, hres⟩, hu⟩ := (hce.2.2 (heightForm J X) (hc X)).mpr ⟨a, hfix⟩
    have hLf (f : ManifoldTestFunction 𝓘(ℝ, E) M) :
        L (includeCompactTest E B hH f) = heightForm J X f := DFunLike.congr_fun hres f
    refine ⟨L, hL, hLf, ?_, fun L' hL' hres' => hu L' ⟨hL', LinearMap.ext hres'⟩⟩
    intro g b
    have hT : Continuous (cutoffFamily E B H) := continuous_induced_dom
    have hleft : Continuous (fun g => heightForm J X (cutoffFamily E B H g b)) :=
      (hc X).comp ((continuous_apply b).comp hT)
    have hright : Continuous (fun g => b.val (p X) * L g) := continuous_const.mul hL
    apply congrFun (hce.2.1.equalizer hleft hright ?_) g
    funext f
    simp only [comp_apply, hLf]
    exact hcut f b X

end Langlands.Stabilization.Local.WeightedReal
