import Langlands.Covering.CentralCoverLocalizedConvolution
import Langlands.Covering.CentralCoverTwistedConvolution
import Langlands.Global.AdelicTwistedConvolutionFibres
import Langlands.Global.AdelicSmoothIwasawaHeight

/-! # Localized transported convolution on a covering parabolic quotient -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj Pointwise Manifold ContDiff

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "S" => InfinitePlotSmoothFunctions F G
local notation "Param" => ComplexCharacterParameter F P
local notation "πf" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom (finite F G)) π
local notation "μ" => coverHaarMeasure hπ

/-- The kernel for transported convolution on the left parabolic fibre through `x`. -/
def coverParabolicFibreKernel (h : E → ℂ) (lam : Param) (x t : E) : ℂ :=
  h t * (hK.heightPower lam (π (x * t)) / hK.heightPower lam (π x))

theorem coverTwistedConvolutionEnd_eq_integral {h : E → ℂ} (hh : IsCoverTestFunction π h)
    (lam : Param) (f : C(E, ℂ)) (x : E) :
    coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f x =
      ∫ t, coverParabolicFibreKernel hK (π := π) h lam x t * f (x * t) ∂μ := by
  rw [coverTwistedConvolutionEnd_apply, coverRightConvolution, ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    unfold parameterTwist coverParabolicFibreKernel
    ring

/-- Along a left parabolic fibre the height ratio in the convolution kernel is constant. -/
theorem coverTwistedConvolutionEnd_parabolic_mul {h : E → ℂ} (hh : IsCoverTestFunction π h)
    (lam : Param) (f : C(E, ℂ)) {a : E} {q : AdelicGroupPoints F P}
    (ha : π a = map F P G p q) (x : E) :
    coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f (a * x) =
      ∫ t, coverParabolicFibreKernel hK (π := π) h lam x t * f (a * (x * t)) ∂μ := by
  rw [coverTwistedConvolutionEnd_eq_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    have hratio := hK.heightPower_ratio_map_mul lam q (π x) (π t)
    simp only [coverParabolicFibreKernel, map_mul, ha]
    rw [hratio, mul_assoc a x t, mul_assoc (h t)]

/-- Transported convolution preserves left invariance under subgroups projecting into
the adelic parabolic. -/
theorem isLeftInvariantUnder_coverTwistedConvolutionEnd {Γ : Subgroup E}
    (hΓ : ∀ a ∈ Γ, ∃ q : AdelicGroupPoints F P, π a = map F P G p q)
    {h : E → ℂ} (hh : IsCoverTestFunction π h) (lam : Param) {f : C(E, ℂ)}
    (hf : IsLeftInvariantUnder Γ f) :
    IsLeftInvariantUnder Γ (coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f) := by
  intro a ha x
  obtain ⟨q, hq⟩ := hΓ a ha
  rw [coverTwistedConvolutionEnd_parabolic_mul hK hπ hsmooth hcalc hh lam f hq,
    coverTwistedConvolutionEnd_eq_integral]
  simp_rw [hf a ha]

/-- A kernel supported over a finite level acts on right invariants when the level
projects into the Iwasawa compact and the kernel support normalizes the level. -/
theorem isRightInvariantUnder_coverTwistedConvolutionEnd {L : Subgroup E} (hLK : L ≤ K.comap π)
    (hNorm : ∀ t : E, πf t ∈ L.map πf → ∀ l ∈ L, t⁻¹ * l * t ∈ L)
    {h : E → ℂ} (hh : IsCoverTestFunction π h)
    (hSupp : HasCoverFiniteProjectionSupport (π := π) (L.map πf) h)
    (lam : Param) {f : C(E, ℂ)} (hf : IsRightInvariantUnder L f) :
    IsRightInvariantUnder L (coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f) := by
  have hHeight (l : E) (hl : l ∈ L) (x : E) :
      hK.heightPower lam (π (x * l)) = hK.heightPower lam (π x) := by
    simp only [map_mul, IsIwasawaCompact.heightPower, hK.height_mul_right (π x) (hLK hl)]
  intro l hl x
  rw [coverTwistedConvolutionEnd_apply, coverTwistedConvolutionEnd_apply, hHeight l hl]
  congr 1
  unfold coverRightConvolution
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    by_cases ht : h t = 0
    · simp only [ht, zero_mul]
    · let b := t⁻¹ * l * t
      have hb : b ∈ L := hNorm t (hSupp t ht) l hl
      have hmove : l * t = t * b := by dsimp [b]; group
      change h t * parameterTwist hK π f lam (x * l * t) =
        h t * parameterTwist hK π f lam (x * t)
      rw [mul_assoc x l t, hmove, ← mul_assoc x t b]
      simp only [parameterTwist, hf b hb, hHeight b hb]

include hπ in
/-- Multiplication by the height power takes smooth archimedean slices to smooth slices. -/
theorem exists_archimedeanSlice_parameterTwist
    (hH : hK.HasSmoothHeightPairings hsmooth) (lam : Param) {f : E → ℂ} {x : E}
    {g : S} (hg : IsArchimedeanSlice π f x g.val) :
    ∃ b : S, IsArchimedeanSlice π (parameterTwist hK π f lam) x b.val := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let w (a : Ai) := hK.heightPower lam (pair F G a (finite F G (π x)))
  have hW : w ∈ S := (isPlotSmooth_iff_contMDiff F G hsmooth w).mpr
    ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).contMDiff.comp (hH lam (finite F G (π x))))
  let t := plotSmoothLeftTranslation F G (infinite F G (π x)) ⟨w, hW⟩
  let b : S := ⟨fun z => g.val z * t.val z, (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr
    ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (((isPlotSmooth_iff_contMDiff F G hsmooth _).mp g.property).prodMk_space
        ((isPlotSmooth_iff_contMDiff F G hsmooth _).mp t.property)))⟩
  refine ⟨b, ?_⟩
  filter_upwards [hg] with y hy z hz
  have hproj : π (x * y) = pair F G (infinite F G (π x) * z) (finite F G (π x)) := by
    apply (split F G).injective
    simp only [split_apply, map_mul, hz, infinite_ofInfinite, finite_ofInfinite, infinite_pair, finite_pair]
    exact Prod.ext rfl (mul_one _)
  change f (x * y) * hK.heightPower lam (π (x * y)) =
    g.val z * hK.heightPower lam (pair F G (infinite F G (π x) * z) (finite F G (π x)))
  rw [hy z hz, hproj]

/-- Transported convolution has smooth archimedean slices for any continuous input. -/
theorem exists_archimedeanSlice_coverTwistedConvolutionEnd
    (hH : hK.HasSmoothHeightPairings hsmooth) {h : E → ℂ} (hh : IsCoverTestFunction π h)
    (lam : Param) (f : C(E, ℂ)) (x : E) :
    ∃ b : S, IsArchimedeanSlice π (coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f) x b.val := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let v := coverContinuousParameterTwist hK hπ lam f
  let w := coverRightConvolution hπ h v
  have hw := (coverRightConvolutionDifferentiation d hsmooth hcalc hπ hh
    v.continuous.locallyIntegrable).2.1
  obtain ⟨g, hg⟩ := hw.2.1 x
  have he : (coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f : E → ℂ) =
      parameterTwist hK π w (-lam) := by
    funext y
    rw [coverTwistedConvolutionEnd_apply]
    simp only [parameterTwist, IsIwasawaCompact.heightPower, map_neg, LinearMap.neg_apply,
      Complex.exp_neg, div_eq_mul_inv]
    rfl
  rw [he]
  exact exists_archimedeanSlice_parameterTwist hK hπ hsmooth hH (-lam) hg

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)

local notation "height" => adelicHeight F G rho
local notation "sourceNorm" => adelicSourceNorm F G rho

include hN in
/-- The transported convolution preserves a nonnegative pointwise height exponent. -/
theorem heightBound_coverTwistedConvolutionEnd {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    {h : E → ℂ} (hh : IsCoverTestFunction π h) (lam : Param) {f : C(E, ℂ)}
    (hf : ∀ x, ‖f x‖ ≤ C * height (π x) ^ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f x‖ ≤ B * height (π x) ^ R := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  have hH (x : A) : 1 ≤ height x := one_le_adelicHeight F G rho hN x
  have hπc := hπ.isCoveringMap.continuous
  obtain ⟨D, hD⟩ := (hh.2.1.isCompact.image ((continuous_adelicHeight F G rho hN).comp hπc)).bddAbove
  obtain ⟨A₀, hA₀⟩ := (hK.isCompact.mul (hh.2.1.isCompact.image hπc)).exists_bound_of_continuousOn
    (hK.continuous_heightPower lam).continuousOn
  have hratio (x t : E) (ht : t ∈ tsupport h) :
      ‖hK.heightPower lam (π (x * t)) / hK.heightPower lam (π x)‖ ≤ max 0 A₀ := by
    obtain ⟨k, hk, he⟩ := hK.exists_height_mul_eq_add (π x) (π t)
    have hpow : hK.heightPower lam (π (x * t)) =
        hK.heightPower lam (π x) * hK.heightPower lam (k * π t) := by
      simp only [map_mul, IsIwasawaCompact.heightPower, he, map_add, Complex.exp_add]
    rw [hpow, mul_div_cancel_left₀ _ (hK.heightPower_ne_zero lam _)]
    exact (hA₀ _ ⟨k, hk, π t, mem_image_of_mem π ht, rfl⟩).trans (le_max_right _ _)
  let B := max 0 A₀ * (C * (max 1 D) ^ R)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hi : Integrable (fun t => ‖h t‖) μ :=
    hh.1.1.norm.integrable_of_hasCompactSupport hh.2.1.norm
  refine ⟨B * (∫ t, ‖h t‖ ∂μ), mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _), fun x => ?_⟩
  rw [coverTwistedConvolutionEnd_eq_integral]
  calc
    _ ≤ ∫ t, (B * height (π x) ^ R) * ‖h t‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hi.const_mul _)
      exact Eventually.of_forall fun t => by
        by_cases ht : t ∈ tsupport h
        · have hb : height (π t) ≤ max 1 D :=
            le_trans (hD ⟨t, ht, rfl⟩) (le_max_right _ _)
          have hxt : height (π (x * t)) ^ R ≤ height (π x) ^ R * (max 1 D) ^ R := by
            rw [← Real.mul_rpow (by linarith [hH (π x)]) (by positivity)]
            apply Real.rpow_le_rpow (by linarith [hH (π (x * t))]) _ hR
            rw [map_mul]
            exact (adelicHeight_mul_le F G rho hN _ _).trans
              (mul_le_mul_of_nonneg_left hb (by linarith [hH (π x)]))
          have hft := (hf (x * t)).trans (mul_le_mul_of_nonneg_left hxt hC)
          simp only [coverParabolicFibreKernel, norm_mul]
          calc
            _ ≤ (‖h t‖ * max 0 A₀) * (C * (height (π x) ^ R * (max 1 D) ^ R)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hratio x t ht) (norm_nonneg _)) hft
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) (le_max_left _ _))
            _ = (B * height (π x) ^ R) * ‖h t‖ := by dsimp [B]; ring
        · simp only [coverParabolicFibreKernel, image_eq_zero_of_notMem_tsupport ht,
            zero_mul, norm_zero, mul_zero, le_refl]
    _ = _ := by rw [integral_const_mul]; ring

include hN in
/-- Transported convolution preserves moderate growth. -/
theorem hasModerateGrowth_coverTwistedConvolutionEnd {h : E → ℂ} (hh : IsCoverTestFunction π h)
    (lam : Param) {f : C(E, ℂ)} (hf : HasModerateGrowth rho π f) :
    HasModerateGrowth rho π (coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f) := by
  obtain ⟨C, hC, r, hbound⟩ := hf
  let scale : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hscale : 0 < scale := pow_pos (Nat.cast_pos.mpr hN) _
  have hH (x : A) : 1 ≤ height x := one_le_adelicHeight F G rho hN x
  have hscaleEq (x : A) : height x = scale * sourceNorm x := adelicHeight_eq_scalar_mul_sourceNorm F G rho x
  have hconv (x : E) : ‖f x‖ ≤ (C * (scale⁻¹) ^ r) * height (π x) ^ max r 0 := by
    have he : sourceNorm (π x) = scale⁻¹ * height (π x) := by
      rw [hscaleEq, ← mul_assoc, inv_mul_cancel₀ hscale.ne', one_mul]
    refine (hbound x).trans ?_
    rw [he, Real.mul_rpow (inv_nonneg.mpr hscale.le) (by linarith [hH (π x)]), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hH (π x)) (le_max_left _ _)) (by positivity)
  obtain ⟨B, hB, hD⟩ := heightBound_coverTwistedConvolutionEnd hK hπ hsmooth hcalc rho hN
    (le_max_right r 0) (by positivity) hh lam hconv
  refine ⟨(B + 1) * scale ^ max r 0, by positivity, max r 0, fun x => (hD x).trans ?_⟩
  rw [hscaleEq, Real.mul_rpow hscale.le (adelicSourceNorm_pos F G rho hN _).le, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith)
    (mul_nonneg (Real.rpow_nonneg hscale.le _) (Real.rpow_nonneg (adelicSourceNorm_pos F G rho hN _).le _))

/-- On a left-invariant space and a fixed compatible finite level, localized transported
convolution preserves the two invariances, smooth archimedean slices and moderate growth. -/
def CoverParabolicConvolutionStatement : Prop :=
  ∀ (Γ L : Subgroup E), (∀ a ∈ Γ, ∃ q : AdelicGroupPoints F P, π a = map F P G p q) →
    IsFiniteLevelSubgroup π L → L ≤ K.comap π →
    (∀ t : E, πf t ∈ L.map πf → ∀ l ∈ L, t⁻¹ * l * t ∈ L) →
    hK.HasSmoothHeightPairings hsmooth →
    ∀ (h : E → ℂ) (hh : IsCoverTestFunction π h),
      HasCoverFiniteProjectionSupport (π := π) (L.map πf) h →
      ∀ (lam : Param) (f : C(E, ℂ)), IsLeftInvariantUnder Γ f → IsRightInvariantUnder L f →
        HasModerateGrowth rho π f →
        let w := coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f
        IsLeftInvariantUnder Γ w ∧ IsSmoothFunction π w ∧ IsRightInvariantUnder L w ∧
          HasModerateGrowth rho π w

include hN in
theorem coverParabolicConvolution : CoverParabolicConvolutionStatement hK hπ hsmooth hcalc rho := by
  intro Γ L hΓ hL hLK hnorm hH h hh hSupp lam f hfΓ hfL hf
  let w := coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh lam f
  have hright := isRightInvariantUnder_coverTwistedConvolutionEnd hK hπ hsmooth hcalc hLK hnorm
    hh hSupp lam hfL
  exact ⟨isLeftInvariantUnder_coverTwistedConvolutionEnd hK hπ hsmooth hcalc hΓ hh lam hfΓ,
    ⟨w.continuous, exists_archimedeanSlice_coverTwistedConvolutionEnd hK hπ hsmooth hcalc hH hh lam f,
      L, hL, hright⟩, hright, hasModerateGrowth_coverTwistedConvolutionEnd hK hπ hsmooth hcalc rho hN hh lam hf⟩

end Langlands.Covering.CentralCover
