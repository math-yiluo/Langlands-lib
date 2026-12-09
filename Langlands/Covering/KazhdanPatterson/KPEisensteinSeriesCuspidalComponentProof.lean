import Langlands.Covering.GenuineCuspidalPairingVanishing
import Langlands.Covering.KazhdanPatterson.KPEisensteinJetCuspidalComponentReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPEisensteinAbsoluteConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Global.AdelicGLIwasawaHeightBound

/-! # Vanishing of the non-Borel cuspidal components of Kazhdan–Patterson Eisenstein series

In the range of absolute convergence, the Eisenstein series `E(·, F ν)` of a flat family through a
section `f ∈ 𝓕₀(ω)` has vanishing cuspidal component along every standard block parabolic subgroup
other than the Borel subgroup (`kpEisensteinSeriesCuspidalComponent`, proving
`KPEisensteinSeriesCuspidalComponentStatement`).

The proof applies `setIntegral_genuineEisensteinSeries_mul_eq_zero` to `Φ = F ν`. The bound
`‖F ν (x)‖ ≤ M · iwasawaWeight (l + Re ν + ρ) (p x)` of the section, the right height bound of the
Iwasawa weight and the summability of the Borel weight over `B(K) \ GL_r(K)` bound the majorant
`∑_γ ‖F ν (σ(γ) g)‖` by a constant times a power of the adelic matrix height of `p g`; the rapid
decrease of the test majorant then gives the finiteness of the integral required there.

See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Function Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Global.PrimitiveAdelicHeight
open Langlands.GeneralLinear.BorelParabolicOrbits
open NormalizedTwoCocycle.Extension (projection inl)
open scoped ENNReal

attribute [local instance] trivialCoefficientAction

private local instance kpLinearScheme_locallyOfFiniteType (K : Type u) [Field K] [NumberField K]
    (r : ℕ) : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

/-- **Vanishing of the non-Borel cuspidal components in the convergent range.** -/
theorem kpEisensteinSeriesCuspidalComponent :
    KPEisensteinSeriesCuspidalComponentStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl ν hdom f hf F hF P hP
    μ hμ F₀ hF₀ χ hχ hdec
  let := D.adelicTopology
  let : MeasurableSpace D.cocycle.Extension := borel _
  have : BorelSpace D.cocycle.Extension := ⟨rfl⟩
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel _
  obtain rfl := hF.eq_flatBorelFamily
  have hcov := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  have : SecondCountableTopology D.cocycle.Extension :=
    Langlands.Covering.CentralCover.IsFiniteCentralCovering.secondCountableTopology hcov
  have : LocallyCompactSpace D.cocycle.Extension :=
    Langlands.Covering.CentralCover.IsFiniteCentralCovering.locallyCompactSpace hcov
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center D.cocycle.Extension :=
    fun z hz => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  have hp : Continuous (kpNumberFieldAdelicProjection D) :=
    kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hlc : Continuous (borelUnipotentSplitting hcent hpow hn hsurj).val :=
    continuous_borelUnipotentSplitting hn hcent hpow hsurj
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hlrat := borelUnipotentSplitting_rational hn hcent hpow
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hsurj
  have hcompat : IsCompatibleBorelLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
      (borelUnipotentSplitting hcent hpow hn hsurj).val :=
    isCompatibleBorelLift_splitting
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hn hcent hpow hsurj
  have hblock : ∀ {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) (Adeles K)),
      (borelUnipotentSplitting hcent hpow hn hsurj).val
        ⟨blockUnipotent h X, blockUnipotent_mem_upperUnipotent h X⟩ =
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h (Multiplicative.ofAdd X) :=
    fun h X => borelUnipotentSplitting_block hn hcent hpow
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hsurj h (Multiplicative.ofAdd X)
  have hfB := kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf
  obtain ⟨M, hM, hbound⟩ :=
    (kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl hf).flatBorelFamily
      D ν
  obtain ⟨⟨hfc, -, -, hlaw⟩, -⟩ := hf
  have hFc : Continuous (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) := by
    have h := (continuous_flatBorelFamily hp hfc).comp'
      (Continuous.prodMk_right (Y := D.cocycle.Extension) ν)
    exact h
  have hFB : ∀ γ ∈ (BlockShape.singletons r).parabolic K, ∀ e,
      flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (σ γ * e) =
        flatBorelFamily (kpNumberFieldAdelicProjection D) f ν e :=
    fun γ hγ e => flatBorelFamily_rational_borel_mul hσ hfB ν hγ e
  obtain ⟨-, hFu⟩ := isBorelInducedLaw_of_isFlatBorelFamily
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    (kpPowerCenterPreimage_le_borelPreimage D c) (kpPowerCenterPreimage_le_borelTorusPreimage D c)
    hlaw hF ν
  have hFN := invariant_borelLift_of_block (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    (borelUnipotentSplitting hcent hpow hn hsurj).val hcompat _ hFu
  obtain ⟨μA, hμA⟩ := exists_isCovolumeOneAdeleHaar K
  have hsinj : Injective σ := fun x y hxy =>
    AdelicGL.rational_injective K r (by rw [← hσ, ← hσ, hxy])
  have hdisc : IsDiscrete (σ.range : Set D.cocycle.Extension) := by
    rw [← range_kpCoverRationalLift D σ]
    exact SetLike.isDiscrete_iff_discreteTopology.mpr
      (Langlands.Covering.CentralCover.rationalLift_discreteTopology hcov
        (isRationalLift_kpCoverRationalLift D σ hσ))
  -- the cuspidal datum of `χ`
  obtain ⟨hχc, hχP, hχN, hχcusp⟩ := hχ
  obtain ⟨a, b, h, ha, hb, X₀, hX₀⟩ :=
    exists_blockUnipotent_not_mem_unipotentSubgroup (Adeles K) hP
  have hnot : ¬ ∀ X : AdelicBlockUnipotent K a b, kpNumberFieldAdelicProjection D
      ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h X) ∈
        P.unipotentSubgroup (Adeles K) := fun hall => hX₀ (by
    rw [← (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).isUnipotentLift h X₀]
    exact hall (Multiplicative.ofAdd X₀))
  -- the majorant of the Borel Eisenstein series grows at most like a power of the height
  obtain ⟨d, M', hM', hmul⟩ := exists_iwasawaWeight_mul_le_height_pow K r
    (fun i => l i + (ν i).re + borelRho r i)
  have hsumm := adelicBorelWeight_summable K r (fun i => l i + (ν i).re) hdom
  have hw0 : ∀ q : RationalParabolicCosets K (BlockShape.singletons r),
      0 ≤ iwasawaWeight K r (fun i => l i + (ν i).re + borelRho r i)
        (AdelicGL.rational K r (Quotient.out q)) := fun q => (iwasawaWeight_pos K r _ _).le
  have hht0 : ∀ g : D.cocycle.Extension,
      0 ≤ AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ d := fun g =>
    pow_nonneg (le_trans zero_le_one (AdelicMatrixHeight.one_le_height K r
      (by omega)
      (kpNumberFieldAdelicProjection D g))) d
  have hMd : ∀ g : D.cocycle.Extension,
      ∑' q : RationalParabolicCosets K (BlockShape.singletons r),
        ‖flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (σ (Quotient.out q) * g)‖ₑ ≤
      ENNReal.ofReal ((∑' q : RationalParabolicCosets K (BlockShape.singletons r),
        iwasawaWeight K r (fun i => l i + (ν i).re + borelRho r i)
          (AdelicGL.rational K r (Quotient.out q))) * (M * M')) *
        ENNReal.ofReal (AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ d) := by
    intro g
    have hC : 0 ≤ M * M' * AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ d :=
      mul_nonneg (mul_nonneg hM.le hM'.le) (hht0 g)
    calc ∑' q : RationalParabolicCosets K (BlockShape.singletons r),
          ‖flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (σ (Quotient.out q) * g)‖ₑ
        ≤ ∑' q : RationalParabolicCosets K (BlockShape.singletons r), ENNReal.ofReal
          (iwasawaWeight K r (fun i => l i + (ν i).re + borelRho r i)
            (AdelicGL.rational K r (Quotient.out q)) *
            (M * M' * AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ d)) := by
          refine ENNReal.tsum_le_tsum fun q => ?_
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ‖flatBorelFamily (kpNumberFieldAdelicProjection D) f ν
              (σ (Quotient.out q) * g)‖ ≤ M * iwasawaWeight K r
                (fun i => l i + (ν i).re + borelRho r i)
                (AdelicGL.rational K r (Quotient.out q) * kpNumberFieldAdelicProjection D g) := by
            have h0 := hbound (σ (Quotient.out q) * g)
            rwa [map_mul, hσ] at h0
          have h2 := hmul (AdelicGL.rational K r (Quotient.out q))
            (kpNumberFieldAdelicProjection D g)
          calc _ ≤ _ := h1
            _ ≤ M * (M' * iwasawaWeight K r (fun i => l i + (ν i).re + borelRho r i)
                  (AdelicGL.rational K r (Quotient.out q)) *
                  AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ d) :=
                mul_le_mul_of_nonneg_left h2 hM.le
            _ = _ := by ring
      _ = ENNReal.ofReal ((∑' q : RationalParabolicCosets K (BlockShape.singletons r),
          iwasawaWeight K r (fun i => l i + (ν i).re + borelRho r i)
            (AdelicGL.rational K r (Quotient.out q))) *
            (M * M' * AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ d)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (hw0 q) hC)
            (hsumm.mul_right _), tsum_mul_right]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (tsum_nonneg hw0) (mul_nonneg hM.le hM'.le))]
          congr 1
          ring
  refine setIntegral_genuineEisensteinSeries_mul_eq_zero
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hn hcent hpow
    (borelUnipotentSplitting hcent hpow hn hsurj).val
    (borelUnipotentSplitting hcent hpow hn hsurj).property hlc hlrat hblock hμA μ hsinj hdisc hF₀
    _ hFc hFB hFN χ hχc hχP h (fun X hX e => hχN h X hX e) (hχcusp h ha hb hnot)
    (fun g => ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (hMd g)) ?_
  refine lt_of_le_of_lt (lintegral_mono fun g => mul_le_mul' (hMd g) le_rfl) ?_
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hdec d)

end Langlands.KazhdanPatterson
