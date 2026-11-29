import Langlands.Global.AdelicNormOneLeviLocalDerivative
import Langlands.Global.AdelicNormOneSiegelRayTail
import Langlands.Global.AdelicLeviSiegelChamberGrowth
import Langlands.Global.AdelicSquareIntegrableInducedAmbientDecayReduction
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction

/-! # Siegel chamber growth of square-integrable inducing derivatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions Geometry.Manifold

section Derivatives

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

private theorem adelicIteratedDirectionalValue_const_smul
    {f : AdelicGroupPoints F G → ℂ} (hf : IsAdelicSmoothFunction F G f) (c : ℂ)
    (D : List (smoothModel F d)) :
    adelicIteratedDirectionalValue hsmooth D (c • f) = c • adelicIteratedDirectionalValue hsmooth D f := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  have hfs b := (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hf.2.1 b)
  induction D with
  | nil => rfl
  | cons X D ih =>
    funext x
    let a := infinite F G x
    let b := finite F G x
    have he : pair F G a b = x := pair_projections F G x
    rw [adelicIteratedDirectionalValue_cons, ih, Pi.smul_apply, adelicIteratedDirectionalValue_cons, ← he,
      adelicDirectionalValue_pair, adelicDirectionalValue_pair]
    exact groupDirectionalValue_const_smul 𝓘(ℝ, smoothModel F d) X c
      (ConstantTermDecay.contMDiff_adelicIteratedDirectionalValue hsmooth f D hfs b) a

end Derivatives

/-- Every iterated orbit derivative of a square-integrable inducing form has
logarithmic Siegel chamber growth, uniformly on compact families of right factors. -/
def SquareIntegrableInducedFormSiegelGrowthStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    ∀ (K : Subgroup (AdelicGroupPoints F G)) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K →
    ∀ (fam : StandardParabolicFamily F G) (hK : IsIwasawaCompact (fam.p fam.bot) K)
      (J : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p J) (fam.iU J) (fam.l J) φ →
    ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
      IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
    ∀ D : List (smoothModel F d),
      fam.HasSiegelChamberGrowth j rho (adelicIteratedDirectionalValue hsmooth D φ)

set_option maxHeartbeats 1200000 in
/-- Fold the local square estimate onto the norm-one Levi quotient. The fold costs at
most a constant times the Levi Siegel modulus, and split equivariance transfers the
resulting bound to the ambient Siegel chamber. -/
theorem squareIntegrableInducedFormSiegelGrowth : SquareIntegrableInducedFormSiegelGrowthStatement := by
  intro F _ _ G _ _ _ K N d rho hsmooth hcalc hKmax fam hK J φ hφ T₀ j hsetup D
  let M := fam.M J
  let M₁ := normOneSubgroup F M
  let A := AdelicGroupPoints F G
  let inclM := map F M G (fam.l J ≫ fam.p J)
  let Dφ := adelicIteratedDirectionalValue hsmooth D φ
  let f := fam.normOneLeviSquareDensity J hK.isCompact φ
  let μ₁ := normOneRationalQuotientHaarMeasure F M
  let Tmass := ∫⁻ q : NormOneRationalQuotient F M, f q.out ∂μ₁
  have hM := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom M.X.hom := hM.isAffineHom
  obtain ⟨T₁, k, hsetupM⟩ := fam.exists_leviSiegelAlgebraicSetup J
  obtain ⟨hMeas, hInv, hMass⟩ := fam.normOneLeviSquareDensity_properties J hK.isCompact rho hsmooth hcalc hφ
  refine fam.hasSiegelChamberGrowth_of_leviSiegelBound j rho J k hsetup hsetupM (f := Dφ) ?_ ?_
  · intro u hu w
    have hTranslate : (fun x : A => φ (map F (fam.P J) G (fam.p J) u * x)) = fam.halfModulus J u • φ := by
      have h := fam.splitComponentRepresentation_eq_of_isSplitComponentEquivariant J hφ.2.1 ⟨u, hu⟩
      rw [zero_add] at h
      exact h
    change adelicIteratedDirectionalValue hsmooth D φ (map F (fam.P J) G (fam.p J) u * w) =
      fam.halfModulus J u * adelicIteratedDirectionalValue hsmooth D φ w
    rw [← ConstantTermDecay.adelicIteratedDirectionalValue_leftMul hsmooth, hTranslate,
      adelicIteratedDirectionalValue_const_smul hsmooth hφ.1.2.1]
    rfl
  · intro t Ω hΩ
    let b₁ := hsetupM.positiveNormOneMap F M fam.T (fam.torus J) fam.ν T₁ k
    let δ := siegelModulus F M fam.T (fam.torus J) fam.ν T₁ k
    obtain ⟨E, C, hE, hLoc⟩ := fam.normOneLeviLocalDerivative J hK rho hsmooth hcalc hKmax φ hφ D Ω hΩ
    obtain ⟨B, hB, hFold⟩ := exists_lintegral_torus_mul_le_siegelModulus hsetupM hM t hE
    refine ⟨Real.sqrt ((C : ℝ) * B * Tmass.toReal), fun b hb w hw => ?_⟩
    have hδ : 0 ≤ δ b := (siegelModulus_pos (fam.torus J) fam.ν k b).le
    have hFold' : (∫⁻ s in E, f (b₁ b * s) ∂(Measure.haar : Measure M₁)) ≤
        ENNReal.ofReal (B * δ b) * Tmass := by
      simpa only [Measure.restrict_univ] using
        hFold b hb f hMeas hInv Set.univ MeasurableSet.univ (Set.subset_univ _)
    have hSq : ‖Dφ (inclM (b₁ b).val * w)‖ₑ ^ 2 ≤
        (C : ℝ≥0∞) * (ENNReal.ofReal (B * δ b) * Tmass) :=
      (hLoc (b₁ b) w hw).trans (mul_le_mul_right hFold' _)
    have hFin : (C : ℝ≥0∞) * (ENNReal.ofReal (B * δ b) * Tmass) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMass.ne)
    have hReal := ENNReal.toReal_mono hFin hSq
    rw [ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (mul_nonneg hB hδ)] at hReal
    change ‖Dφ (inclM (b₁ b).val * w)‖ ≤ _
    calc
      _ = Real.sqrt (‖Dφ (inclM (b₁ b).val * w)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((C : ℝ) * (B * δ b * Tmass.toReal)) := Real.sqrt_le_sqrt hReal
      _ = Real.sqrt ((C : ℝ) * B * Tmass.toReal) * Real.sqrt (δ b) := by
        rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg C.coe_nonneg hB) ENNReal.toReal_nonneg)]
        congr 1
        ring

end Langlands.Global
