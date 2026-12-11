import Langlands.Representation.RealReductive.CartanPairingIntegrability
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.CartanWeylDiscriminant
import Langlands.Representation.RealReductive.InvariantIntegralRegularityRankOneStatement
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent

/-! # Uniform Cartan orbital bounds from positive Schwartz functions -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
open scoped Langlands.RealReductive ENNReal NNReal

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- An increasing sequence of nonnegative Schwartz functions whose supremum dominates
the norm of `W`, with uniform bounds in the given finite list of Schwartz seminorms. -/
def HasSchwartzMajorizingSequence (d : R.IwasawaCoordinates) (W : R.zeroGroup → ℂ)
    {n : ℕ} (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ) : Prop :=
  ∃ (f : ℕ → R.zeroGroup → ℝ) (B : Fin n → ℝ≥0),
    Monotone f ∧ (∀ j g, 0 ≤ f j g) ∧ (∀ g, ‖W g‖ₑ ≤ ⨆ j, ENNReal.ofReal (f j g)) ∧
    (∀ j, R.schwartzSpace d (fun g => (f j g : ℂ))) ∧
    ∀ j i, schwartzDerivativeSeminorm d (left i) (right i) (s i) (fun g => (f j g : ℂ)) ≤ B i

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

private theorem norm_realRootSign (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (h : R.cartanSubgroup 𝔥) (hh : R.IsRegular (h : G)) :
    ‖(R.realRootSign 𝔥 Φ h : ℂ)‖ = 1 := by
  classical
  have hn := R.realRootSign_ne_zero_of_isRegular hR h𝔥 Φ h hh
  rw [Complex.norm_real, Real.norm_eq_abs]
  let a := (∏ α ∈ Φ.filter (R.IsRealCartanRoot 𝔥),
    (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ))).re
  change (↑(SignType.sign a) : ℝ) ≠ 0 at hn
  change |(↑(SignType.sign a) : ℝ)| = 1
  generalize SignType.sign a = ε at hn ⊢
  cases ε <;> simp_all

/-- The bound on the order-zero orbital Schwartz seminorm extends to a continuous
weight dominated by increasing nonnegative tests with the corresponding uniform bounds. -/
theorem exists_normalizedAbsoluteCartanOrbitalIntegral_bound_of_majorants
    (hReg : InvariantIntegralRegularityRankOneStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hRank : R.HasSplitRankAtMostOne)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hComp : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (W : ℝ → R.zeroGroup → ℂ) (hW : ∀ r, Continuous (W r))
    (hApprox : ∀ (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (t : Fin n → ℝ),
      ∃ r : ℝ, 0 ≤ r ∧ HasSchwartzMajorizingSequence d (W r) left right t) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ K : ℝ, ∀ h : R.cartanSubgroup 𝔥, R.IsRegular (h : G) →
      Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (h : R.zeroGroup) (W r)) ν ∧
      R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν (W r) h ≤ K := by
  obtain ⟨Φ, hΦ⟩ := R.exists_isCartanPositiveSystem h𝔥
  have hLocal := hReg A G R hR hRank 𝔥 h𝔥 Φ hΦ d μ μH ν hComp
  obtain ⟨C, n, left, right, t, hC⟩ := hLocal.2.2.1 [] 0 le_rfl
  obtain ⟨r, hr, f, B, hMono, hNonneg, hDom, hSchwartz, hB⟩ := hApprox n left right t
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
  let V := centralizingOrbitFunction H (h : R.zeroGroup) (W r)
  have hF (j : ℕ) : Integrable (F j) ν := by
    have hI := hLocal.1 _ (hSchwartz j) x hxMem
    simpa only [hx] using hI
  have hFPos (j : ℕ) (q : LeftQuotient H) : F j q = (‖F j q‖ : ℂ) := by
    induction q using Quotient.inductionOn with
    | h z =>
      simp only [F, centralizingOrbitFunction_mk hCentral, Complex.norm_real,
        Real.norm_of_nonneg (hNonneg j _)]
  have hFBound (j : ℕ) : ENNReal.ofReal (D * ∫ q, ‖F j q‖ ∂ν) ≤ (K : ℝ≥0∞) := by
    obtain ⟨E, hSmooth, hExt⟩ := hLocal.2.1 _ (hSchwartz j)
    have hEx : E x = R.invariantIntegral 𝔥 Φ ν (fun g => (f j g : ℂ)) x := hExt x hxMem
    have hEq : ‖E x‖ = D * ∫ q, ‖F j q‖ ∂ν := by
      rw [hEx, invariantIntegral, norm_mul, norm_mul, norm_realRootSign hR h𝔥 _ hxReg, one_mul]
      change D * ‖∫ q, centralizingOrbitFunction H (x.val.1 : R.zeroGroup)
        (fun g => (f j g : ℂ)) q ∂ν‖ = _
      rw [hx]
      change D * ‖∫ q, F j q ∂ν‖ = _
      have hIntEq : (∫ q, F j q ∂ν) = Complex.ofReal (∫ q, ‖F j q‖ ∂ν) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (ae_of_all _ (hFPos j))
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
      centralizingOrbitFunction H (h : R.zeroGroup) (W r) (Quotient.mk _ z))
    simp only [centralizingOrbitFunction_mk hCentral]
    exact (hW r).comp ((continuous_inv.mul continuous_const).mul continuous_id)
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

end Langlands.RealReductive.RealReductiveGroup
