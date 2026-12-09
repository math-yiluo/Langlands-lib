import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Analysis.HilbertSchmidtEvaluationProof
import Langlands.Covering.CentralCoverRelativeCuspidalRapidDecay
import Langlands.Global.AdelicMinimalIwasawaFiniteWeight

/-! # Compact cuspidal restriction on a weighted covering frame -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff ENNReal NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.Analysis.OperatorIdeals Langlands.GroupScheme Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions Langlands.LinearAlgebra.RationalSpan
open AdelicGroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
open RepresentationGrowth StandardParabolicFamily WeightedSiegel

private theorem compactL2_of_uniform_evaluation
    {B : Type w} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {Y : Type v} [MeasurableSpace Y] {measure : Measure Y} [IsFiniteMeasure measure]
    (ev : Y → B →L[ℂ] ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hMeas : ∀ q : B, AEStronglyMeasurable (fun x => ev x q) measure)
    (hBound : ∀ᵐ x ∂measure, ‖ev x‖ ≤ C) :
    ∃ T : B →L[ℂ] Lp ℂ 2 measure, IsHilbertSchmidt T ∧ IsCompactOperator T ∧
      ∀ q : B, (T q : Y → ℂ) =ᵐ[measure] fun x => ev x q := by
  let g : Y → ℝ := fun _ => C
  have hg : MemLp g 2 measure := memLp_const C
  have hpoint (q : B) : ∀ᵐ x ∂measure, ‖ev x q‖ ≤ ‖(‖q‖ • g) x‖ := by
    filter_upwards [hBound] with x hx
    change ‖ev x q‖ ≤ ‖‖q‖ * C‖
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hC, mul_comm]
    exact (ContinuousLinearMap.le_opNorm (ev x) q).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hm (q : B) : MemLp (fun x => ev x q) 2 measure :=
    (hg.const_smul ‖q‖).of_le (hMeas q) (hpoint q)
  let t (q : B) := (hm q).toLp (fun x => ev x q)
  have ht (q : B) : (t q : Y → ℂ) =ᵐ[measure] fun x => ev x q := (hm q).coeFn_toLp
  let A : B →ₗ[ℂ] Lp ℂ 2 measure :=
    { toFun := t
      map_add' := by
        intro q r
        apply Lp.ext
        filter_upwards [ht (q + r), ht q, ht r, Lp.coeFn_add (t q) (t r)] with x hqr hq hr hadd
        rw [hqr, hadd, Pi.add_apply, hq, hr, map_add]
      map_smul' := by
        intro c q
        apply Lp.ext
        filter_upwards [ht (c • q), ht q, Lp.coeFn_smul c (t q)] with x hc hq hsmul
        rw [RingHom.id_apply, hc, hsmul, Pi.smul_apply, hq, map_smul] }
  let T := A.mkContinuous (eLpNorm g 2 measure).toReal (fun q => by
    change ‖t q‖ ≤ _
    rw [Lp.norm_toLp]
    have hnorm := eLpNorm_mono_ae (p := 2) (hMeas q) (hpoint q)
    rw [eLpNorm_const_smul] at hnorm
    calc
      _ ≤ (‖(‖q‖ : ℝ)‖ₑ * eLpNorm g 2 measure).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hg.eLpNorm_ne_top) hnorm
      _ = _ := by rw [ENNReal.toReal_mul]; simp [mul_comm])
  have hHS : IsHilbertSchmidt T :=
    (hilbertSchmidtUniformEvaluation.{w, v, w} B Y measure T ev C hC ht hBound).1
  exact ⟨T, hHS, hilbertSchmidtCompact B (Lp ℂ 2 measure) T hHS, ht⟩

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "Δ" => simpleRelativeRoots 𝓕.i 𝓕.ν
local notation "B₀" => (Subtype.mk ∅ (empty_subset Δ) : Idx)
local notation "P₀" => Standard.parabolicScheme 𝓕.i 𝓕.ν ∅
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "t₀" => torusToStandardParabolic F G 𝓕.T 𝓕.i 𝓕.ν
local notation "H₀" => RealCharacterDual F P₀
local notation "A₀" => intrinsicSubgroup F 𝓕.T
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "Z" => WeightedSiegel.DomainQuotient F p₀

private instance : IsClosedImmersion (p₀).hom.hom.left :=
  Standard.isClosedSubgroup_parabolicHom 𝓕.i 𝓕.ν ∅

private instance : IsAffine (P₀).X.left := isAffine_of_isAffineHom (p₀).hom.hom.left

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace H₀ := borel H₀
private local instance : BorelSpace H₀ := ⟨rfl⟩

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom 𝓕.i 𝓕.ν ∅) K) (hπ : IsFiniteCentralCovering π)

private theorem finiteMeasure_coverFrame_of_domain (ell : H₀ → ℝ) (hell : Continuous ell)
    (S : Set H₀) (hS : MeasurableSet S)
    (hfinite : IsFiniteMeasure (domainMeasure F p₀ hK ell (domainHeight F p₀ hK ⁻¹' S))) :
    IsFiniteMeasure (coverFrameMeasure hK hπ ell S) := by
  have hb : frameMeasure hK ell S univ =
      domainMeasure F p₀ hK ell (domainHeight F p₀ hK ⁻¹' S) univ := by
    rw [← map_mk_frameMeasure hK ell hell S hS,
      Measure.map_apply (LeftCosetSpace.measurable_mk _) MeasurableSet.univ, Set.preimage_univ]
  have he : coverFrameMeasure hK hπ ell S univ =
      (coverHaarScalarFactor hπ : ℝ≥0∞) * frameMeasure hK ell S univ := by
    calc
      _ = Measure.map π (coverFrameMeasure hK hπ ell S) univ := by
        rw [Measure.map_apply hπ.isCoveringMap.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
      _ = _ := by rw [map_coverFrameMeasure hK hπ ell hell S hS]; simp [Measure.smul_apply]
  exact ⟨by rw [he, hb]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfinite.measure_univ_lt_top⟩

private theorem ae_height_mem_of_coverFrame (ell : H₀ → ℝ) (S : Set H₀) (hS : MeasurableSet S) :
    ∀ᵐ x ∂coverFrameMeasure hK hπ ell S, hK.height (π x) ∈ S := by
  let region := (hK.height ∘ π) ⁻¹' S
  have hreg : MeasurableSet region := (hK.continuous_height.comp hπ.isCoveringMap.continuous).measurable hS
  rw [ae_iff]
  change coverFrameMeasure hK hπ ell S regionᶜ = 0
  rw [coverFrameMeasure, withDensity_apply _ hreg.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hreg.compl] with x hx
  change π x ∉ hK.height ⁻¹' S at hx
  change chamberDensity F p₀ hK ell S (π x) = (0 : ℝ≥0∞)
  unfold chamberDensity
  exact Set.indicator_of_notMem hx (fun g : A => ENNReal.ofReal (Real.exp (-2 * ell (hK.height g))))

variable {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (rT : T₀ ⟶ 𝓕.T)
  (I : Type u) [Fintype I] (e : 𝓕.T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))

local notation "W" => smoothModel F d
local notation "height" => adelicHeight F G rho

/-- On a weighted frame of finite mass controlled by the split-torus height coordinates,
the restriction of a smooth relatively cuspidal family is a compact Hilbert–Schmidt operator. -/
def CoverIwasawaCuspidalRestrictionStatement : Prop :=
  ∀ (hπ : IsFiniteCentralCovering π), IsRationalLift π σ →
  IsSiegelAlgebraicSetup F G 𝓕.T 𝓕.i 𝓕.ν T₀ rT → 0 < N →
  ∀ (K : Subgroup A) (hK : IsIwasawaCompact p₀ K),
  ∃ (a : H₀ → A₀) (c : ℝ), Continuous a ∧ 0 < c ∧
    (∀ h, characterLog F P₀ (positivePointMap F P₀ 𝓕.T t₀ (a h)) = h) ∧
    ∀ (P : Idx) (Zχ : Set (characterLattice 𝓕.T)), ratSpan (Δ ∪ Zχ) = ⊤ →
    ∀ (b : ℝ≥0ˣ) (B : ℝ), 0 ≤ B →
    ∀ (ell : H₀ → ℝ), Continuous ell → ∀ (S : Set H₀), MeasurableSet S →
    ∀ b₁ : ℝ,
    (∀ h ∈ S, c * ‖positiveLogCoordinates F I e (a h)‖ ≤ 2 * ell h + b₁) →
    (∀ h ∈ S, let a₀ := a h
      (∀ α ∈ Δ, b ≤ normCharacter F 𝓕.T α a₀) ∧
      (∀ χ ∈ Zχ, |logNormHom F 𝓕.T a₀.val χ| ≤ B) ∧
      (∀ α ∈ Δ \ P.val, |logNormHom F 𝓕.T a₀.val α| ≤ B)) →
    ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
    ∀ (X : Type w) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (ev : E → X →L[ℂ] ℂ) (hf : ∀ q, IsSmoothFunction π (fun x => ev x q)),
    (∀ q, IsLeftInvariantUnder Λ (fun x => ev x q)) →
    (∀ q, IsLeftInvariantUnder (j.lift P).range (fun x => ev x q)) →
    (∀ q, IsRightInvariantUnder L (fun x => ev x q)) →
    (∀ q, j.IsCuspidalAlong P (fun x => ev x q)) →
    ∀ R : ℝ, 0 ≤ R →
    (∀ s : List W, ∃ C : ℝ, 0 ≤ C ∧ ∀ q x,
      ‖coverEnvelopingValue hcalc (hf q) (adelicDirectionalWordEnveloping hG s) x‖ ≤
        C * height (π x) ^ R * ‖q‖) →
    let measure := coverFrameMeasure hK hπ ell S
    ∃ T : X →L[ℂ] Lp ℂ 2 measure, IsHilbertSchmidt T ∧ IsCompactOperator T ∧
      ∀ q : X, (T q : E → ℂ) =ᵐ[measure] fun x => ev x q

theorem coverIwasawaCuspidalRestriction :
    CoverIwasawaCuspidalRestrictionStatement.{u, v, w} j rT I e hG hcalc rho := by
  intro hπ hσ hsetup hN K hK
  obtain ⟨a, Ω, ha, hΩ, hLog, hrep, c, hc, hFin⟩ :=
    adelicMinimalIwasawaFiniteWeight F 𝓕.i 𝓕.ν rT I e hsetup K hK
  refine ⟨a, c, ha, hc, hLog, ?_⟩
  intro P Zχ hSpan b B hB ell hell S hS b₁ hWeight hBoundary L hL X _ _ _ ev hf hfR hfU hfL hcusp R hR hGrow
  let S₀ := domainHeight F p₀ hK ⁻¹' S
  have hS₀ : MeasurableSet S₀ := (continuous_domainHeight F p₀ hK).measurable hS
  have hfinite := hFin ell S₀ hS₀ b₁ (fun z hz => hWeight (domainHeight F p₀ hK z) hz)
  let measure := coverFrameMeasure hK hπ ell S
  let : IsFiniteMeasure measure := finiteMeasure_coverFrame_of_domain hK hπ ell hell S hS hfinite
  let Ω' := (fun z : normOneSubgroup F P₀ => map F P₀ G p₀ z) '' Ω
  have hΩ' : IsCompact Ω' := hΩ.image ((map F P₀ G p₀).continuous.comp continuous_subtype_val)
  have hEqRange : SubgroupFunctor.range p₀ = SubgroupFunctor.range (𝓕.p B₀) :=
    (Standard.isRepresentedBy_parabolicHom 𝓕.i 𝓕.ν ∅).2.trans (𝓕.isCompatible B₀).parabolic_eq.symm
  have hΩ'P : Ω' ⊆ ((map F (𝓕.P B₀) G (𝓕.p B₀)).toMonoidHom.range : Set A) := by
    rintro _ ⟨z, -, rfl⟩
    have hz : map F P₀ G p₀ z ∈ (SubgroupFunctor.range p₀).carrier _ := ⟨z.val, rfl⟩
    rw [hEqRange] at hz
    exact hz
  let K' : Set E := π ⁻¹' (K : Set A)
  have hK' : IsCompact K' := hπ.isProperMap.isCompact_preimage hK.isCompact
  let Yf := (finite F G '' Ω') * (finite F G '' (K : Set A))
  have hYf : IsCompact Yf := (hΩ'.image (finite F G).continuous).mul
    (hK.isCompact.image (finite F G).continuous)
  have hSpan' : ratSpan (((fun α : characterLattice 𝓕.T => 𝟙 𝓕.T ≫ α) '' Δ) ∪ Zχ) = ⊤ := by
    simpa only [Category.id_comp, Set.image_id'] using hSpan
  obtain ⟨C, hC, hdecay⟩ := j.coverRelativeCuspidalRapidDecay (𝟙 𝓕.T) hG hcalc rho hπ hσ
    𝓕.maximalSplit.1.1 hN P Zχ hSpan' b B hB Ω' K' hΩ' hK' hΩ'P Yf hYf L hL
    X (fun q x => ev x q) (fun q => ‖q‖) (fun _ => norm_nonneg _) hf
    hfR hfU hfL hcusp R hR hGrow 0
  refine compactL2_of_uniform_evaluation ev C hC (fun q => (hf q).1.aestronglyMeasurable) ?_
  filter_upwards [ae_height_mem_of_coverFrame hK hπ ell S hS] with x hx
  obtain ⟨q₀, z, hz, k, hk, hpk⟩ := hrep (π x)
  let a₀ := a (hK.height (π x))
  obtain ⟨hch, hZ, hOut⟩ := hBoundary (hK.height (π x)) hx
  let dlt := map F P₀ G p₀ (rational F P₀ q₀)
  have hdlt : dlt ∈ ΓP := ⟨_, ⟨q₀, rfl⟩, rfl⟩
  let l := parabolicRationalLift σ p₀ ⟨dlt, hdlt⟩
  have hlπ : π l = dlt := hσ _
  obtain ⟨p, hp⟩ := hπ.surjective (map F P₀ G p₀ z)
  obtain ⟨t, ht⟩ := hπ.surjective (positivePointMap F G 𝓕.T 𝓕.i a₀)
  let k₀ := (p * t)⁻¹ * (l * x)
  have hRep : p * t * k₀ = l * x := by simp only [k₀, mul_inv_cancel_left]
  have hk₀ : π k₀ = k := by
    change π ((p * t)⁻¹ * (l * x)) = k
    simp only [map_mul, map_inv, hp, ht, hlπ, dlt, hpk, a₀, inv_mul_cancel_left]
  have hpΩ : π p ∈ Ω' := ⟨z, hz, hp.symm⟩
  have ht' : π t = positiveMap F G 𝓕.T 𝓕.i 𝓕.T (𝟙 𝓕.T) a₀ := by
    have hi : CommGroupScheme.groupHom (𝟙 𝓕.T) ≫ 𝓕.i = 𝓕.i := Category.id_comp _
    simpa only [positiveMap, positivePointMap, hi] using ht
  have ha₀ : a₀ ∈ weakSimpleRootChamber F 𝓕.T 𝓕.T (𝟙 𝓕.T) G 𝓕.i 𝓕.ν b := by
    intro α hα
    simpa only [Category.id_comp] using hch α hα
  have hOut' : ∀ α ∈ Δ \ P.val, |logNormHom F 𝓕.T a₀.val (𝟙 𝓕.T ≫ α)| ≤ B := by
    simpa only [Category.id_comp] using hOut
  have hfin : finite F G (π (p * t * k₀)) ∈ Yf := by
    simp only [map_mul, hk₀, ht, finite_positivePointMap F 𝓕.T 𝓕.i 𝓕.maximalSplit.1.1, mul_one]
    exact Set.mul_mem_mul ⟨_, hpΩ, rfl⟩ ⟨k, hk, rfl⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro q
  have hd := hdecay q p hpΩ a₀ ha₀ hZ hOut' t ht' k₀ (by change π k₀ ∈ K; rwa [hk₀]) hfin
  have heval : ev (l * x) q = ev x q := hfR q l ⟨⟨dlt, hdlt⟩, rfl⟩ x
  rw [pow_zero, mul_one, hRep, heval] at hd
  exact hd

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
