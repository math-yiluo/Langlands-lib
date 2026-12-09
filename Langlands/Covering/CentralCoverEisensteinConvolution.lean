import Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence
import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Covering.CentralCoverWeightedSiegelMeasure
import Langlands.Global.EisensteinConstantTerm.Height

/-! # Right convolution of the regular covering Eisenstein series -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

section Interchange

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (hπ : IsFiniteCentralCovering π)

local notation "Cosets" => ParabolicRationalCosets F p

/-- A summable majorant on the translated kernel support allows termwise right convolution. -/
theorem coverRightConvolution_eisensteinSeries {φ : E → ℂ} (hφ : Continuous φ)
    (lam : ComplexCharacterParameter F P) {h : E → ℂ} (hh : Continuous h)
    (hc : HasCompactSupport h) (x : E) {b : Cosets → ℝ} (hb : Summable b)
    (hbound : ∀ q : Cosets, ∀ g ∈ tsupport h,
      ‖parameterTwist hK π φ lam (σ q.out * (x * g))‖ ≤ b q) :
    Summable (fun q : Cosets => coverRightConvolution hπ h (parameterTwist hK π φ lam) (σ q.out * x)) ∧
      coverRightConvolution hπ h (eisensteinSeries hK π σ φ lam) x =
        ∑' q : Cosets, coverRightConvolution hπ h (parameterTwist hK π φ lam) (σ q.out * x) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : LocallyCompactSpace E := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let measure := coverHaarMeasure hπ
  let f (q : Cosets) (g : E) := h g * parameterTwist hK π φ lam (σ q.out * (x * g))
  have hTwist : Continuous (parameterTwist hK π φ lam) :=
    hφ.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hf (q : Cosets) : Continuous (f q) :=
    hh.mul (hTwist.comp (continuous_const.mul (continuous_const.mul continuous_id)))
  have hint (q : Cosets) : Integrable (f q) measure :=
    (hf q).integrable_of_hasCompactSupport (hc.mul_right (f' := fun g =>
      parameterTwist hK π φ lam (σ q.out * (x * g))))
  have hhint : Integrable (fun g => ‖h g‖) measure := (hh.integrable_of_hasCompactSupport hc).norm
  have hnorm (q : Cosets) (g : E) : ‖f q g‖ ≤ ‖h g‖ * b q := by
    by_cases hg : h g = 0
    · simp [f, hg]
    · change ‖h g * parameterTwist hK π φ lam (σ q.out * (x * g))‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound q g (subset_tsupport _ hg)) (norm_nonneg _)
  have hmajorant (q : Cosets) : ∫ g, ‖f q g‖ ∂measure ≤ (∫ g, ‖h g‖ ∂measure) * b q := by
    rw [← integral_mul_const]
    exact integral_mono (hint q).norm (hhint.mul_const _) (hnorm q)
  have hsum : Summable (fun q => ∫ g, ‖f q g‖ ∂measure) :=
    Summable.of_nonneg_of_le (fun q => integral_nonneg fun g => norm_nonneg _)
      hmajorant (hb.mul_left _)
  have heq (q : Cosets) :
      coverRightConvolution hπ h (parameterTwist hK π φ lam) (σ q.out * x) = ∫ g, f q g ∂measure := by
    unfold coverRightConvolution
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [f, mul_assoc]
  refine ⟨Summable.of_norm_bounded hsum (fun q => ?_), ?_⟩
  · rw [heq]
    exact norm_integral_le_integral_norm _
  · rw [tsum_congr heq, integral_tsum_of_summable_integral_norm hint hsum]
    unfold coverRightConvolution
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change h g * (∑' q : Cosets, parameterTwist hK π φ lam (σ q.out * (x * g))) =
      ∑' q : Cosets, h g * parameterTwist hK π φ lam (σ q.out * (x * g))
    rw [tsum_mul_left]

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- Termwise convolution transfers a finite convolution eigenrelation from the
twisted inducing function to the Eisenstein series. -/
theorem coverEisenstein_convolutionEigenrelation {I : Type*} [Fintype I]
    {φ : E → ℂ} (lam : ComplexCharacterParameter F P) (h : I → E → ℂ)
    (b : I → ℂ) (c : ℂ) (x : E)
    (hconv : ∀ i, Summable (fun q : Cosets =>
        coverRightConvolution hπ (h i) (parameterTwist hK π φ lam) (σ q.out * x)) ∧
      coverRightConvolution hπ (h i) (eisensteinSeries hK π σ φ lam) x =
        ∑' q : Cosets, coverRightConvolution hπ (h i) (parameterTwist hK π φ lam) (σ q.out * x))
    (heig : ∀ y, ∑ i, b i * coverRightConvolution hπ (h i) (parameterTwist hK π φ lam) y =
      c * parameterTwist hK π φ lam y) :
    ∑ i, b i * coverRightConvolution hπ (h i) (eisensteinSeries hK π σ φ lam) x =
      c * eisensteinSeries hK π σ φ lam x := by
  calc
    _ = ∑ i, ∑' q : Cosets,
        b i * coverRightConvolution hπ (h i) (parameterTwist hK π φ lam) (σ q.out * x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hconv i).2, tsum_mul_left]
    _ = ∑' q : Cosets, ∑ i,
        b i * coverRightConvolution hπ (h i) (parameterTwist hK π φ lam) (σ q.out * x) := by
      rw [Summable.tsum_finsetSum fun i _ => (hconv i).1.mul_left _]
    _ = ∑' q : Cosets, c * parameterTwist hK π φ lam (σ q.out * x) :=
      tsum_congr fun q => heig _
    _ = _ := by
      rw [tsum_mul_left]
      rfl

end Interchange

/-- One regularity threshold permits termwise convolution with every continuous
compactly supported kernel on the covering. -/
def CoverEisensteinConvolutionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (hπ : IsFiniteCentralCovering π),
      IsRationalLift π σ → IsUnipotentLift π σ _ jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (φ : E → ℂ),
    Continuous φ → IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ (h : E → ℂ), Continuous h → HasCompactSupport h → ∀ x : E,
      Summable (fun q : ParabolicRationalCosets F p =>
        coverRightConvolution hπ h (parameterTwist hK π φ lam) (σ q.out * x)) ∧
      coverRightConvolution hπ h (eisensteinSeries hK π σ φ lam) x =
        ∑' q : ParabolicRationalCosets F p,
          coverRightConvolution hπ h (parameterTwist hK π φ lam) (σ q.out * x)

theorem coverEisensteinConvolution : CoverEisensteinConvolutionStatement.{u,v} := by
  intro F _ _ G P M U A _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU
    E _ _ _ π σ jU hπ hσ hjU K hK N rho φ hφc hφinv hφgrowth
  obtain ⟨R, hR⟩ := coverEisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hφinv hφgrowth
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  refine ⟨R, fun lam hlam h hh hc x => ?_⟩
  let C := (fun g : E => x * g) '' tsupport h
  have hC : IsCompact C := hc.image (continuous_const.mul continuous_id)
  obtain ⟨b, hb, hmajorant⟩ := hR C hC n e {e.symm lam} isCompact_singleton (by
    rintro s rfl
    simpa only [LinearEquiv.apply_symm_apply] using hlam)
  refine coverRightConvolution_eisensteinSeries hK hπ hφc lam hh hc x hb fun q g hg => ?_
  simpa only [LinearEquiv.apply_symm_apply] using
    hmajorant q (x * g) (mem_image_of_mem _ hg) (e.symm lam) rfl

end Langlands.Covering.CentralCover
