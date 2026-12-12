import Langlands.Representation.RealReductive.CartanCharacterWeightFiniteCover
import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement

/-! # Uniform spherical orbital bounds from invariant integral regularity -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
open scoped Langlands.RealReductive ENNReal NNReal

open private norm_realRootSign from
  Langlands.Representation.RealReductive.CartanOrbitalWeightMajorants
open private exists_cartanCompatibleMeasure from
  Langlands.Representation.RealReductive.CartanWeylPairingLocalization

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- A spherical weight whose normalized absolute orbital integrals are uniformly bounded
over the regular points of one Cartan subgroup. -/
def HasUniformSphericalOrbitalBound (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (d : R.IwasawaCoordinates) (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∃ K : ℝ, ∀ h : R.cartanSubgroup 𝔥, R.IsRegular (h : G) →
    Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (h : R.zeroGroup)
      (sphericalXiWeight d r)) ν ∧
    R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν (sphericalXiWeight d r) h ≤ K

/-- The general order-zero seminorm estimate gives a bound for one spherical weight
on each Cartan quotient with compatible measures. -/
theorem hasUniformSphericalOrbitalBound_of_invariantIntegralRegularity
    (hReg : InvariantIntegralRegularityStatement.{u, v}) (hR : R.IsConnectedRealPoints)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hComp : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν) :
    HasUniformSphericalOrbitalBound 𝔥 d ν := by
  obtain ⟨Φ, hΦ⟩ := R.exists_isCartanPositiveSystem h𝔥
  have hLocal := hReg A G R hR 𝔥 h𝔥 Φ hΦ d μ μH ν hComp
  obtain ⟨C, n, left, right, t, hC⟩ := hLocal.2.2.1 [] 0 le_rfl
  obtain ⟨r, hr, f, B, hMono, hNonneg, hDom, hSchwartz, hB⟩ :=
    R.exists_sphericalXiWeight_schwartzMajorants (connectedRealPointsInnerType A G R hR) d μ
      left right t
  let K : ℝ≥0 := C * ∑ i, B i
  refine ⟨r, hr, K, fun h hh => ?_⟩
  let H := R.cartanSubgroup 𝔥
  obtain ⟨x, hx⟩ := R.rhoCoverProjection_surjective 𝔥 Φ h
  change x.val.1 = h at hx
  have hxReg : R.IsRegular (x.val.1 : G) := hx.symm ▸ hh
  have hxMem : x ∈ R.rhoCoverRegularSet 𝔥 Φ := fun α hα =>
    R.cartanRootCharacter_ne_one_of_regular hR h𝔥 (hΦ.isCartanRoot hα) x.val.1 hxReg
  let D := ‖R.weylDenominator 𝔥 Φ x‖
  have hD : 0 < D := norm_pos_iff.mpr (R.weylDenominator_ne_zero_of_isRegular hR h𝔥 hΦ x hxReg)
  have hCentral : H ≤ Subgroup.centralizer {(h : R.zeroGroup)} :=
    fun _ hz => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR h𝔥.1 hz h.2).eq
  let F (j : ℕ) := centralizingOrbitFunction H (h : R.zeroGroup) (fun g => (f j g : ℂ))
  let V := centralizingOrbitFunction H (h : R.zeroGroup) (sphericalXiWeight d r)
  have hF (j : ℕ) : Integrable (F j) ν := by
    simpa only [hx] using hLocal.1 _ (hSchwartz j) x hxMem
  have hFPos (j : ℕ) (q : LeftQuotient H) : F j q = (‖F j q‖ : ℂ) := by
    induction q using Quotient.inductionOn with
    | h z =>
      simp only [F, centralizingOrbitFunction_mk hCentral, Complex.norm_real,
        Real.norm_of_nonneg (hNonneg j _)]
  have hFBound (j : ℕ) : ENNReal.ofReal (D * ∫ q, ‖F j q‖ ∂ν) ≤ (K : ℝ≥0∞) := by
    obtain ⟨E, hSmooth, hExt⟩ := hLocal.2.1 _ (hSchwartz j)
    have hIntEq : (∫ q, F j q ∂ν) = Complex.ofReal (∫ q, ‖F j q‖ ∂ν) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ (hFPos j))
    have hEq : ‖E x‖ = D * ∫ q, ‖F j q‖ ∂ν := by
      rw [hExt x hxMem, invariantIntegral, norm_mul, norm_mul,
        norm_realRootSign hR h𝔥 _ hxReg, one_mul]
      change D * ‖∫ q, centralizingOrbitFunction H (x.val.1 : R.zeroGroup)
        (fun g => (f j g : ℂ)) q ∂ν‖ = _
      rw [hx]
      change D * ‖∫ q, F j q ∂ν‖ = _
      rw [hIntEq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    rw [← hEq]
    have hPoint : ENNReal.ofReal ‖E x‖ ≤
        R.rhoCoverSchwartzSeminorm 𝔥 Φ (R.rhoCoverImaginaryRegularSet 𝔥 Φ) [] 0 E := by
      have hxImag : x ∈ R.rhoCoverImaginaryRegularSet 𝔥 Φ := fun α hα _ => hxMem α hα
      unfold rhoCoverSchwartzSeminorm
      refine le_iSup_of_le x (le_iSup_of_le hxImag ?_)
      simp [rhoCoverIteratedDerivative]
    refine hPoint.trans ((hC _ (hSchwartz j) E hSmooth hExt).trans ?_)
    change _ ≤ ((C * ∑ i, B i : ℝ≥0) : ℝ≥0∞)
    push_cast
    gcongr with i
    exact hB j i
  have hDomOrbit (q : LeftQuotient H) : ‖V q‖ₑ ≤ ⨆ j, ENNReal.ofReal ‖F j q‖ := by
    induction q using Quotient.inductionOn with
    | h z =>
      simp only [V, F, centralizingOrbitFunction_mk hCentral, Complex.norm_real,
        Real.norm_of_nonneg (hNonneg _ _)]
      exact hDom _
  have hMonoOrbit : Monotone (fun j q => ENNReal.ofReal ‖F j q‖) := by
    intro i j hij q
    induction q using Quotient.inductionOn with
    | h z =>
      simp only [F, centralizingOrbitFunction_mk hCentral, Complex.norm_real,
        Real.norm_of_nonneg (hNonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (hMono hij _)
  have hLin : ENNReal.ofReal D * (∫⁻ q, ‖V q‖ₑ ∂ν) ≤ (K : ℝ≥0∞) := by
    calc
      _ ≤ ENNReal.ofReal D * ∫⁻ q, ⨆ j, ENNReal.ofReal ‖F j q‖ ∂ν :=
        mul_le_mul_of_nonneg_left (lintegral_mono hDomOrbit) bot_le
      _ = ⨆ j, ENNReal.ofReal (D * ∫ q, ‖F j q‖ ∂ν) := by
        rw [lintegral_iSup' (fun j => (hF j).norm.aemeasurable.ennreal_ofReal)
          (ae_of_all _ fun q i j hij => hMonoOrbit hij q),
          ENNReal.mul_iSup]
        congr 1
        funext j
        rw [ENNReal.ofReal_mul hD.le, ofReal_integral_eq_lintegral_ofReal (hF j).norm]
        exact ae_of_all _ fun _ => norm_nonneg _
      _ ≤ _ := iSup_le hFBound
  have hV : Continuous V := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    change Continuous (fun z : R.zeroGroup =>
      centralizingOrbitFunction H (h : R.zeroGroup) (sphericalXiWeight d r) (Quotient.mk _ z))
    simp only [centralizingOrbitFunction_mk hCentral]
    exact (continuous_sphericalXiWeight d r).comp
      ((continuous_inv.mul continuous_const).mul continuous_id)
  have hInt : Integrable V ν := by
    refine ⟨hV.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    by_contra! hTop
    rw [top_le_iff.mp hTop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hD)] at hLin
    exact ENNReal.coe_ne_top (top_le_iff.mp hLin)
  refine ⟨hInt, ?_⟩
  have hDisc : D = Real.sqrt |R.weylDiscriminant (h : G)| := by
    simpa only [D, hx] using R.norm_weylDenominator_eq_sqrt_abs_discriminant h𝔥 hΦ x
  unfold normalizedAbsoluteCartanOrbitalIntegral
  rw [← hDisc]
  change D * (∫ q, ‖V q‖ ∂ν) ≤ K
  have hReal := ENNReal.toReal_mono ENNReal.coe_ne_top hLin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.coe_toReal] at hReal
  convert hReal using 2
  rw [show (fun q => ‖V q‖ₑ) = fun q => ENNReal.ofReal ‖V q‖ from
      funext fun q => (ofReal_norm (V q)).symm,
    ← ofReal_integral_eq_lintegral_ofReal hInt.norm (ae_of_all _ fun _ => norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]

/-- General invariant integral regularity and a polynomial bound for the normalized
regular character imply that the character is integrable against a spherical weight. -/
theorem exists_integrable_mul_sphericalXiWeight_of_invariantIntegralRegularity
    (hReg : InvariantIntegralRegularityStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (d : R.IwasawaCoordinates)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {growth : ℝ} (hGrowthNonneg : 0 ≤ growth)
    (hGrowth : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
        Real.sqrt |R.weylDiscriminant (s : G)| * ‖Θ (s : R.zeroGroup)‖ ≤
          C * (1 + R.cartanLength (s : G)) ^ growth) :
    ∃ r : ℝ, 0 ≤ r ∧ Integrable (fun g => Θ g * sphericalXiWeight d r g) μ := by
  obtain ⟨L, hL, hLen⟩ := R.exists_cartanLength_le_mul_cartanLength_conj
  refine exists_integrable_mul_sphericalXiWeight_of_cartanEstimates_with_local_weight
    hR d hχ hΘ hGrowthNonneg (fun 𝔥 h𝔥 => ⟨L, hL, fun s x _ => ?_⟩) ?_ hGrowth
  · simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hLen 𝔥 h𝔥 s (x : G)
  · intro 𝔥 h𝔥
    obtain ⟨μH, hμH, hRight, ν, hComp⟩ := exists_cartanCompatibleMeasure hR h𝔥.1 μ
    obtain ⟨r, hr, K, hK⟩ :=
      hasUniformSphericalOrbitalBound_of_invariantIntegralRegularity hReg hR h𝔥 d μ μH ν hComp
    exact ⟨r, hr, μH, hμH, hRight, ν, K, hComp, hK⟩

end Langlands.RealReductive.RealReductiveGroup
