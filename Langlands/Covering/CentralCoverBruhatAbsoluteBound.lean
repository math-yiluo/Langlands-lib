import Langlands.Covering.CentralCoverConstantTermBruhat
import Langlands.Covering.CentralCoverConstantTermOrbitHeightBound

/-! # Absolute bounds for individual covering Bruhat contributions -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints EisensteinConstantTerm RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

variable {F : Type u} [Field F] [NumberField F]
  {G P Q V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left]
  (p : P ⟶ G) (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {I : Type w} [Fintype I] (w : I → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
  (pieces : I → Subgroup (AdelicGroupPoints F G))
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E)
  (hjV : IsUnipotentLift π σ _ jV)

local notation "A" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
local notation "Cosets[" i "]" => OuterCosets (rationalImage F q) (pieces i)
local notation "μ[" i "]" => stabilizerMeasure F p (iV ≫ q) (innerAdelicPoint F G (w i))

/-- In a single Bruhat contribution, the absolute values of the stabilizer
integrals are summable, with total bounded by the absolute sum bound on the
radical orbit of the external point. -/
def CoverBruhatAbsoluteBoundAtStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹Fintype I›
  have := hπ
  have := hσ
  have := hjV
  LeviSubgroup.IsGeometricUnipotentRadical iV → IsDoubleCosetRepresentatives F q p w →
    (∀ i, pieces i = (rationalImage F q ⊓ (rationalImage F p).map
      (MulAut.conj (innerAdelicPoint F G (w i))).toMonoidHom) ⊔ rationalImage F (iV ≫ q)) →
    ∀ Φ : E → ℂ, Continuous Φ →
      (∀ z : rationalSubgroup F G, z.val ∈ rationalImage F p → ∀ e : E, Φ (σ z * e) = Φ e) →
      ∀ (e : E) (B : ℝ), 0 ≤ B →
        (∀ n : A, ∑' c : ParabolicRationalCosets F p, ‖Φ (σ c.out * (jV n * e))‖ₑ ≤ ENNReal.ofReal B) →
        ∀ i : I,
          let b (c : Cosets[i]) :=
            ‖∫ x, coverStabilizerIntegrand p (iV ≫ q) σ jV (w i) Φ (rationalImageLift q σ c.out * e) x
              ∂μ[i]‖
          Summable b ∧ (∑' c, b c) ≤ B

set_option maxHeartbeats 650000 in
theorem coverBruhatAbsoluteBoundAt :
    CoverBruhatAbsoluteBoundAtStatement p q iV w pieces hπ hσ jV hjV := by
  intro hV hw hpieces Φ hΦ hInv e B hB hBd
  classical
  let absΦ (x : E) : ℂ := ‖Φ x‖
  have habs : Continuous absΦ := Complex.continuous_ofReal.comp hΦ.norm
  have habsInv (z : rationalSubgroup F G) (hz : z.val ∈ rationalImage F p) (e : E) :
      absΦ (σ z * e) = absΦ e := by simp only [absΦ, hInv z hz e]
  have habsNorm (x : E) : ‖absΦ x‖ₑ = ‖Φ x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (Complex.norm_of_nonneg (norm_nonneg (Φ x)))
  obtain ⟨_, hSum, hCT⟩ := coverConstantTermBruhat F G P Q V p q iV hV I w hw pieces hpieces
    E π σ hπ hσ jV hjV absΦ habs habsInv e (ENNReal.ofReal B) ENNReal.ofReal_ne_top
    (fun n => by simpa only [habsNorm] using hBd n)
  let normInt (i : I) (c : Cosets[i]) :=
    ∫ x, ‖coverStabilizerIntegrand p (iV ≫ q) σ jV (w i) Φ (rationalImageLift q σ c.out * e) x‖ ∂μ[i]
  have hnonneg (i) (c : Cosets[i]) : 0 ≤ normInt i c := integral_nonneg fun _ => norm_nonneg _
  have hIntegral (i) (c : Cosets[i]) :
      (∫ x, coverStabilizerIntegrand p (iV ≫ q) σ jV (w i) absΦ (rationalImageLift q σ c.out * e) x
        ∂μ[i]) = (normInt i c : ℂ) := by
    simp only [coverStabilizerIntegrand, absΦ, normInt, integral_complex_ofReal]
  have hNormSum (i) : Summable (normInt i) := by
    simpa only [hIntegral, Complex.reCLM_apply, Complex.ofReal_re, Function.comp_def] using
      (hSum i).mapL Complex.reCLM
  let Eabs (y : E) := ∑' c : ParabolicRationalCosets F p, absΦ (σ c.out * y)
  have hCTRe : (coverSubgroupConstantTerm (iV ≫ q) jV Eabs e).re = ∑ i, ∑' c, normInt i c := by
    change Complex.reCLM (coverSubgroupConstantTerm (iV ≫ q) jV Eabs e) = _
    rw [show coverSubgroupConstantTerm (iV ≫ q) jV Eabs e = _ from hCT, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.reCLM.map_tsum (hSum i)]
    exact tsum_congr fun c => by simp only [hIntegral, Complex.reCLM_apply, Complex.ofReal_re]
  have : IsClosed (A : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (iV ≫ q)
  let ν := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range (iV ≫ q))
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iV ≫ q))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iV ≫ q)
      hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  let : IsProbabilityMeasure ν :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
  have hCTBound : ‖coverSubgroupConstantTerm (iV ≫ q) jV Eabs e‖ ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ofReal_norm]
    unfold coverSubgroupConstantTerm
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal B ∂ν := by
        apply lintegral_mono
        intro x
        refine enorm_tsum_le_tsum_enorm.trans ?_
        simpa only [habsNorm] using hBd x.out
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  intro i
  let b (c : Cosets[i]) :=
    ‖∫ x, coverStabilizerIntegrand p (iV ≫ q) σ jV (w i) Φ (rationalImageLift q σ c.out * e) x ∂μ[i]‖
  have hb (c : Cosets[i]) : b c ≤ normInt i c := norm_integral_le_integral_norm _
  have hbSum : Summable b :=
    (hNormSum i).of_norm_bounded fun c => by
      have hb₀ : 0 ≤ b c := norm_nonneg _
      rw [Real.norm_of_nonneg hb₀]
      exact hb c
  refine ⟨hbSum, (hbSum.tsum_le_tsum hb (hNormSum i)).trans ?_⟩
  have hTerm := Finset.single_le_sum (f := fun i => ∑' c, normInt i c)
    (fun j _ => tsum_nonneg (hnonneg j)) (Finset.mem_univ i)
  rw [← hCTRe] at hTerm
  exact hTerm.trans ((Complex.re_le_norm _).trans hCTBound)

variable {M U : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine P.X.left]
  [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : T.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hT : IsSplitTorus T.toGrp) (hTmax : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {jU : parabolicUnipotentImage F p iU →* E} (hjU : IsUnipotentLift π σ _ jU)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (φ : E → ℂ)

/-- In the regular convergence region, each covering Eisenstein Bruhat
contribution has an absolute outer sum bounded by a fixed power of height
in the external covering argument. -/
def CoverEisensteinBruhatAbsoluteBoundStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›
  have := ‹IsAffine P.X.left›
  have := ‹IsClosedImmersion p.hom.hom.left›
  have := ‹IsTopologicalGroup E›
  have := ‹Fintype I›
  have := hπ
  have := hσ
  have := hjU
  have := hjV
  have := hN
  have := hrho
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsDoubleCosetRepresentatives F q p w →
    (∀ i, pieces i = (rationalImage F q ⊓ (rationalImage F p).map
      (MulAut.conj (innerAdelicPoint F G (w i))).toMonoidHom) ⊔ rationalImage F (iV ≫ q)) →
    Continuous φ → IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    HasModerateGrowth rho π φ →
      ∃ R : ℝ, ∀ lam, r.IsRegularParameter hT hTmax R lam →
        ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ (e : E) (i : I),
          let b (c : Cosets[i]) :=
            ‖∫ x, coverStabilizerIntegrand p (iV ≫ q) σ jV (w i) (parameterTwist hK π φ lam)
              (rationalImageLift q σ c.out * e) x ∂μ[i]‖
          Summable b ∧ (∑' c, b c) ≤ C * adelicHeight F G rho (π e) ^ d

theorem coverEisensteinBruhatAbsoluteBound :
    CoverEisensteinBruhatAbsoluteBoundStatement p q iV w pieces hπ hσ jV hjV r hT hTmax hK hjU rho hN hrho φ := by
  intro hG hU hV hw hpieces hφc hφ hGrowth
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iV ≫ q))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iV ≫ q)
      hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  obtain ⟨R, hR⟩ :=
    coverConstantTermOrbitHeightBound r hT hTmax hπ hσ hjU hK rho hN hrho hG hU hφ hGrowth
  refine ⟨R, fun lam hlam => ?_⟩
  obtain ⟨d, hd, hBd⟩ := hR lam hlam
  obtain ⟨C, hC, hbound⟩ := hBd V (iV ≫ q) jV hjV
  let Φ := parameterTwist hK π φ lam
  have hΦc : Continuous Φ :=
    hφc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hΦP (z : rationalSubgroup F G) (hz : z.val ∈ rationalImage F p) (e : E) :
      Φ (σ z * e) = Φ e := parameterTwist_rational_mul hK hσ hjU hφ r.isCompatible.levi hU lam z hz e
  refine ⟨C, d, hC, hd, fun e => ?_⟩
  exact coverBruhatAbsoluteBoundAt p q iV w pieces hπ hσ jV hjV hV hw hpieces Φ hΦc hΦP e _
    (mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (one_le_adelicHeight F G rho hN _)) _)) (hbound e)

end Langlands.Covering.CentralCover
