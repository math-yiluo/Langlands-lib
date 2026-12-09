import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyProof

/-! # Holomorphy of Borel intertwining integrals restricted at finite places -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Metric Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Analysis.SeveralComplex
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.AdelicGindikinKarpelevich Langlands.Global.IwasawaWeightPlaceFactorization
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

local notation "p" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ

/-- The Borel intertwining integral over the points whose unipotent coordinates are integral at
all finite places outside `S`. -/
def kpPlaceSetIntertwiningIntegral (μ : @Measure (Adeles K) (borel (Adeles K)))
    (S : Finset (Global.FinitePlace K)) (w : Equiv.Perm (Fin (m + 1)))
    (f : D.cocycle.Extension → ℂ) (g : D.cocycle.Extension) : ℂ :=
  letI := D.adelicTopology
  letI : MeasurableSpace (Adeles K) := borel (Adeles K)
  ∫ Y in AdelicCoordinateExhaustion.integralOutside _ S,
    borelIntertwiningIntegrand U w f g Y ∂(Measure.pi fun _ => μ)

section Analytic

local instance : MeasurableSpace (Adeles K) := borel (Adeles K)
local instance : BorelSpace (Adeles K) := ⟨rfl⟩
local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K

variable {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin (m + 1) → ℝ}
  (hl : IsKPEisensteinExponent D c ω l)
  {H : Subgroup D.cocycle.Extension} (hc : kpPowerCenterPreimage D c ≤ H)
  (hB : H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  {ω' : H →* ℂˣ} (hω' : IsKPStarCharacter D c σ H hc ω ω')
  {f : D.cocycle.Extension → ℂ}
  (hf : f ∈ (letI := D.adelicTopology;
    borelInducedFunctions (kpNumberFieldAdelicProjection D)
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) H hB ω'))
  (μ : Measure (Adeles K)) [μ.IsAddHaarMeasure]

include hl hω' hf

/-- The place-set intertwining integrand is integrable in the local positive chamber. The
condition on `g` makes the projection of the integrand's argument integral outside the same
finite set `S`. -/
theorem integrableOn_kpPlaceSetIntertwiningIntegrand
    (S : Finset (Global.FinitePlace K)) (w : Equiv.Perm (Fin (m + 1)))
    (g : D.cocycle.Extension) (hg : IsIntegralOutside S (p g))
    {ν : Fin (m + 1) → ℂ}
    (hν : ∀ i j : Fin (m + 1), j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re) :
    letI := D.adelicTopology
    IntegrableOn (borelIntertwiningIntegrand U w (flatBorelFamily p f ν) g)
      (AdelicCoordinateExhaustion.integralOutside _ S) (Measure.pi fun _ => μ) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let a : Fin (m + 1) → ℝ := (fun i => (ν i).re) + fun i => l i + borelRho (m + 1) i
  let e (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles K) : D.cocycle.Extension :=
    (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix w Y) * g
  have he (Y) : p (e Y) = inversionElement w Y * p g := by
    have h := map_jacquetPoint D hOpen hπ hA σ hσ 1 w Y
    simp only [one_mul, map_one] at h
    change p (((σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix w Y)) * g) = _
    rw [map_mul, h]
  have hec : Continuous e := by
    exact (continuous_const.mul ((continuous_borelUnipotentLift U).comp
      (continuous_weylInversionMatrix w))).mul continuous_const
  have hfc := (mem_borelInducedFunctions p U H hB ω' f).mp hf |>.1
  have hpair : Continuous fun Y => (ν, e Y) := continuous_const.prodMk hec
  have hcont :=
    (continuous_flatBorelFamily (kpNumberFieldAdelicProjection_continuous D hOpen hπ) hfc).comp hpair
  obtain ⟨M, hM, hbound⟩ :=
    kpStarSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hc hB hl hω' hf S
  obtain ⟨C, _, hC⟩ := exists_iwasawaWeight_mul_le_of_isCompact K (m + 1) a
    (isCompact_singleton (x := p g))
  have hGK := integrableOn_iwasawaWeight μ S (s := a) (w := w)
    (fun i j hij _ => sub_lt_of_dominant hν hij)
  change IntegrableOn (fun Y => flatBorelFamily p f ν (e Y)) _ _
  refine Integrable.mono' (hGK.const_mul (M * C)) hcont.aestronglyMeasurable
    ((ae_restrict_iff' (AdelicCoordinateExhaustion.measurableSet_integralOutside S)).mpr
      (Eventually.of_forall fun Y hY => ?_))
  have hint : IsIntegralOutside S (p (e Y)) := by
    rw [he]
    exact isIntegralOutside_mul (isIntegralOutside_inversionElement hY) hg
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, norm_mul, norm_borelIwasawaHeightCharacter]
  calc iwasawaWeight K (m + 1) (fun i => (ν i).re) (p (e Y)) * ‖f (e Y)‖
      ≤ iwasawaWeight K (m + 1) (fun i => (ν i).re) (p (e Y)) *
          (M * iwasawaWeight K (m + 1) (fun i => l i + borelRho (m + 1) i) (p (e Y))) :=
        mul_le_mul_of_nonneg_left (hbound (e Y) hint) (iwasawaWeight_pos K (m + 1) _ _).le
    _ = M * iwasawaWeight K (m + 1) a (p (e Y)) := by rw [iwasawaWeight_add]; ring
    _ ≤ (M * C) * iwasawaWeight K (m + 1) a (inversionElement w Y) := by
        rw [he, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC _ _ (Set.mem_singleton _)) hM.le

/-- The place-set intertwining integral of a flat section is complex differentiable throughout the
local positive chamber. -/
theorem differentiableOn_kpPlaceSetIntertwiningIntegral
    (S : Finset (Global.FinitePlace K)) (w : Equiv.Perm (Fin (m + 1)))
    (g : D.cocycle.Extension) (hg : IsIntegralOutside S (p g)) :
    DifferentiableOn ℂ (fun ν => kpPlaceSetIntertwiningIntegral D hOpen hπ hA σ hσ μ S w
      (flatBorelFamily p f ν) g)
      {ν : Fin (m + 1) → ℂ | ∀ i j : Fin (m + 1), j.val = i.val + 1 →
        l j + (ν j).re < l i + (ν i).re} := by
  let := D.adelicTopology
  let T := AdelicCoordinateExhaustion.integralOutside ↥(permutationInversions (m + 1) w⁻¹) S
  let W := {ν : Fin (m + 1) → ℂ | ∀ i j : Fin (m + 1), j.val = i.val + 1 →
    l j + (ν j).re < l i + (ν i).re}
  let G (ν : Fin (m + 1) → ℂ) := borelIntertwiningIntegrand U w (flatBorelFamily p f ν) g
  have hint (ν) (hν : ν ∈ W) : Integrable (G ν) ((Measure.pi fun _ => μ).restrict T) :=
    integrableOn_kpPlaceSetIntertwiningIntegrand D c hOpen hπ hA σ hσ hl hc hB hω' hf μ S w g hg hν
  change DifferentiableOn ℂ (fun ν => ∫ Y, G ν Y ∂((Measure.pi fun _ => μ).restrict T)) W
  refine differentiableOn_integral_of_locally_integrable_bound _ G
    (fun Y => (isFlatBorelFamily_flatBorelFamily p f).differentiable _) ?_
  intro ν₀ hν₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_setOf_strictDecreasing l) ν₀ hν₀
  have hhalf : 0 < δ / 2 := by positivity
  have hvert (b : Fin (m + 1) → Bool) : borelBoxVertex ν₀ (δ / 2) b ∈ W :=
    hball (mem_ball.mpr ((dist_borelBoxVertex_le ν₀ hhalf.le b).trans_lt (by linarith)))
  refine ⟨δ / 2, hhalf, fun Y => ∑ b : Fin (m + 1) → Bool, ‖G (borelBoxVertex ν₀ (δ / 2) b) Y‖,
    integrable_finsetSum _ fun b _ => (hint _ (hvert b)).norm, fun ν hν => ⟨?_, fun Y => ?_⟩⟩
  · exact (hint ν (hball (ball_subset_ball (by linarith) hν))).aestronglyMeasurable
  · exact norm_flatBorelFamily_le_sum_vertices p f ν₀ (abs_re_sub_le_of_mem_ball hν) _

end Analytic

end Langlands.KazhdanPatterson
