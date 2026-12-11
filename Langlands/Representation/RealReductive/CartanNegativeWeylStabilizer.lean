import Langlands.Representation.RealReductive.CartanImaginaryPhase
import Langlands.Representation.RealReductive.CartanImaginaryWeylDenominator
import Langlands.Representation.RealReductive.CartanWeylOrbitalIntegral
import Langlands.Representation.RealReductive.RhoCoverHaar

/-! # Cancellation of a Cartan Fourier coefficient under a negative Weyl stabilizer -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical Filter MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
  _root_.Topology

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Φ Φ₀ ΦI : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- The product of an invariant integral extension with the inverse of a genuine
character descends continuously to the Cartan subgroup. -/
theorem exists_continuous_fourierIntegrand (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (F : R.rhoCover 𝔥 Φ → ℂ) (hF : Continuous F)
    (hExtend : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ ν f x)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter 𝔥 Φ η) :
    ∃ B : R.cartanSubgroup 𝔥 → ℂ, Continuous B ∧
      ∀ x, B x.val.1 = F x * (↑((η x)⁻¹) : ℂ) := by
  let ψ (x : R.rhoCover 𝔥 Φ) := F x * (↑((η x)⁻¹) : ℂ)
  let p := R.rhoCoverProjection 𝔥 Φ
  have hp : IsQuotientMap p := (isOpenMap_rhoCoverProjection Φ).isQuotientMap
    (continuous_rhoCoverProjection Φ) (R.rhoCoverProjection_surjective 𝔥 Φ)
  have hψ : Continuous ψ := hF.mul (Units.continuous_val.comp hη.1.inv)
  have hConst (x y : R.rhoCover 𝔥 Φ) (hxy : x.val.1 = y.val.1) : ψ x = ψ y := by
    have hsq : y.val.2 ^ 2 = x.val.2 ^ 2 := by
      rw [(R.mem_rhoCover 𝔥).mp y.2, (R.mem_rhoCover 𝔥).mp x.2, hxy]
    rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [show y = x from Subtype.ext (Prod.ext hxy.symm h)]
    · have hCoords : y.val = (x.val.1, -x.val.2) := Prod.ext hxy.symm h
      have hDeck : y = rhoCoverDeck * x :=
        Subtype.ext (hCoords.trans (rhoCoverDeck_mul x).symm)
      have hFy : F y = -F x := by
        rw [hDeck]
        exact invariantIntegralExtension_deck_odd hR h𝔥 hΦ ν f F hF hExtend x
      change F x * (↑((η x)⁻¹) : ℂ) = F y * (↑((η y)⁻¹) : ℂ)
      rw [hFy, hη.2 x y hxy.symm h, inv_neg, Units.val_neg, neg_mul_neg]
  obtain ⟨s, hs⟩ := (R.rhoCoverProjection_surjective 𝔥 Φ).hasRightInverse
  let B := ψ ∘ s
  have hB (x : R.rhoCover 𝔥 Φ) : B x.val.1 = ψ x :=
    hConst _ x (hs (p x))
  have hEq : B ∘ p = ψ := funext hB
  refine ⟨B, hp.continuous_iff.mpr ?_, hB⟩
  rw [hEq]
  exact hψ

/-- The descended integrand can be evaluated on any pair of regular lifts to
the adapted and the imaginary-root covers. -/
theorem fourierIntegrand_eq_on_regular (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hI : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI)
    (hI' : Φ.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI) {X : 𝔥}
    (hAdapt : ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (F : R.rhoCover 𝔥 Φ → ℂ)
    (hExtend : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ ν f x)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} {ηI : R.rhoCover 𝔥 ΦI →* ℂˣ}
    (hTransfer : R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ ΦI η ηI)
    (B : R.cartanSubgroup 𝔥 → ℂ) (hB : ∀ x, B x.val.1 = F x * (↑((η x)⁻¹) : ℂ))
    (x₀ : R.rhoCover 𝔥 Φ₀) (xI : R.rhoCover 𝔥 ΦI) (hh : x₀.val.1 = xI.val.1)
    (hreg : R.IsRegular (((xI.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)) :
    B xI.val.1 =
      (-1) ^ ((Φ \ Φ₀).filter
        (fun α => ¬ R.IsRealCartanRoot 𝔥 α ∧ ¬ R.IsImaginaryCartanRoot 𝔥 α)).card *
      (R.weylDenominator 𝔥 ΦI xI *
        (‖R.weylDenominator 𝔥 Φ₀ x₀‖ / ‖R.weylDenominator 𝔥 ΦI xI‖ : ℝ) *
        cartanOrbitalIntegral 𝔥 ν (xI.val.1 : R.zeroGroup) f * (↑((ηI xI)⁻¹) : ℂ)) := by
  let x : R.rhoCover 𝔥 Φ :=
    rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan h𝔥) hΦ₀ hΦ x₀
  have hxBase : x.val.1 = xI.val.1 := hh
  have hxReg : x ∈ R.rhoCoverRegularSet 𝔥 Φ := by
    intro α hα
    rw [hxBase]
    exact cartanRootCharacter_ne_one_of_regular hR h𝔥 (hΦ.isCartanRoot hα) xI.val.1 hreg
  conv_lhs => rw [← hxBase, hB x, hExtend x hxReg]
  exact invariantIntegral_fourier_transfer hR h𝔥 hΦ hΦ₀ hI hI' hAdapt ν f hTransfer
    x x₀ xI rfl hh hreg

/-- A negative imaginary Weyl stabilizer forces the genuine Fourier coefficient to vanish. -/
theorem invariantIntegralExtension_negativeStabilizer_coefficient_eq_zero
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hI : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = Φ.filter (R.IsImaginaryCartanRoot 𝔥)) {X : 𝔥}
    (hAdapt : ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μH : Measure (R.cartanSubgroup 𝔥))
    [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (hν : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (f : R.zeroGroup → ℂ) (F : R.rhoCover 𝔥 Φ → ℂ) (hF : Continuous F)
    (hExtend : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ ν f x)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter 𝔥 Φ η)
    {ηI : R.rhoCover 𝔥 (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) →* ℂˣ}
    (hTransfer : R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) η ηI)
    (hNeg : R.HasNegativeImaginaryStabilizer 𝔥 (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) ηI) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μCover : Measure (R.rhoCover 𝔥 Φ)) [μCover.IsHaarMeasure],
      (∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover) = 0 := by
  let : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
  let : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
  intro μCover _
  let hInner := connectedRealPointsInnerType 𝔸 G R hR
  let ΦI := Φ.filter (R.IsImaginaryCartanRoot 𝔥)
  obtain ⟨B, hB, hLift⟩ := exists_continuous_fourierIntegrand hR h𝔥 hΦ ν f F hF hExtend hη
  obtain ⟨n, Q, hQ, hSign, hFix⟩ := hNeg
  have hQ' : Q = ΦI.image (R.normalizerTransport hInner h𝔥 n) :=
    (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hInner h𝔥 n ΦI Q).mp hQ
  have hSign' : R.imaginarySignature 𝔥 ΦI (ΦI.image (R.normalizerTransport hInner h𝔥 n)) = -1 :=
    hQ' ▸ hSign
  have hOddReg (h : R.cartanSubgroup 𝔥) (hreg : R.IsRegular ((h : R.zeroGroup) : G)) :
      B (R.cartanConj 𝔥 n h) = -B h := by
    obtain ⟨x₀, hx₀⟩ := R.rhoCoverProjection_surjective 𝔥 Φ₀ h
    obtain ⟨xI, hxI⟩ := R.rhoCoverProjection_surjective 𝔥 ΦI h
    let y₀ := rhoCoverWeylHom hInner h𝔥 hΦ₀ n x₀
    let yI := imaginaryRhoCoverWeylHom hInner h𝔥 n hΦ xI
    have hy₀ : y₀.val.1 = R.cartanConj 𝔥 n h := congrArg (R.cartanConj 𝔥 n) hx₀
    have hyI : yI.val.1 = R.cartanConj 𝔥 n h := congrArg (R.cartanConj 𝔥 n) hxI
    have hxreg : R.IsRegular ((xI.val.1 : R.zeroGroup) : G) := by
      rw [show xI.val.1 = h from hxI]
      exact hreg
    have hyreg : R.IsRegular ((yI.val.1 : R.zeroGroup) : G) := by
      rw [hyI]
      have hc := R.weylDiscriminant_conj hR ((n : R.zeroGroup) : G)⁻¹ ((h : R.zeroGroup) : G)
      rw [inv_inv] at hc
      exact fun he => hreg (hc.symm.trans he)
    have hDen : R.weylDenominator 𝔥 ΦI yI = -R.weylDenominator 𝔥 ΦI xI := by
      change R.weylDenominator 𝔥 (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) yI = _
      rw [show yI = imaginaryRhoCoverWeylHom hInner h𝔥 n hΦ xI by rfl,
        weylDenominator_imaginaryRhoCoverWeylHom, hSign', neg_one_mul]
    have hNorm : ‖R.weylDenominator 𝔥 Φ₀ y₀‖ = ‖R.weylDenominator 𝔥 Φ₀ x₀‖ :=
      norm_weylDenominator_rhoCoverWeylHom hInner h𝔥 n hΦ₀ x₀
    have hChar : ηI yI = ηI xI := by
      apply Units.ext
      exact ((hFix xI).trans (rhoCoverWeylTranslate_imaginary_eq hInner h𝔥 n hΦ hQ
        (fun x => (ηI x : ℂ)) xI)).symm
    rw [← hyI, fourierIntegrand_eq_on_regular hR h𝔥 hΦ hΦ₀ hI rfl hAdapt ν f F hExtend
      hTransfer B hLift y₀ yI (hy₀.trans hyI.symm) hyreg,
      hNorm, hChar, hDen, norm_neg, hyI,
      cartanOrbitalIntegral_cartanConj hR h𝔥 n μ μH ν hν f h,
      ← show xI.val.1 = h from hxI,
      fourierIntegrand_eq_on_regular hR h𝔥 hΦ hΦ₀ hI rfl hAdapt ν f F hExtend
        hTransfer B hLift x₀ xI (hx₀.trans hxI.symm) hxreg]
    simp only [neg_mul, mul_neg, ΦI]
  have hClosed : IsClosed {h | B (R.cartanConj 𝔥 n h) = -B h} :=
    isClosed_eq (hB.comp (continuous_cartanConj n)) hB.neg
  have hOdd (h : R.cartanSubgroup 𝔥) : B (R.cartanConj 𝔥 n h) = -B h := by
    obtain ⟨c, hc, hc0, hcReg⟩ := R.exists_eventually_isRegular_cartanSubgroup_curve hR h𝔥.1 h
    have ht : Tendsto c (𝓝[≠] (0 : ℝ)) (𝓝 h) :=
      (hc.tendsto' 0 _ hc0).mono_left nhdsWithin_le_nhds
    exact hClosed.mem_of_tendsto ht (hcReg.mono fun t ht => hOddReg (c t) ht)
  let μBase := Measure.map (R.rhoCoverProjection 𝔥 Φ) μCover
  let : μBase.IsHaarMeasure := isHaarMeasure_map_rhoCoverProjection Φ μCover
  have hMap := map_cartanConj_eq_self hR h𝔥 n μBase
  have hi := integral_map (μ := μBase) (continuous_cartanConj n).measurable.aemeasurable
    hB.aestronglyMeasurable
  rw [hMap] at hi
  simp_rw [hOdd, integral_neg] at hi
  calc
    _ = ∫ h, B h ∂μBase := by
      simp_rw [← hLift]
      exact (integral_map (continuous_rhoCoverProjection Φ).measurable.aemeasurable
        hB.aestronglyMeasurable).symm
    _ = 0 := neg_eq_self.mp hi.symm

end Langlands.RealReductive.RealReductiveGroup
