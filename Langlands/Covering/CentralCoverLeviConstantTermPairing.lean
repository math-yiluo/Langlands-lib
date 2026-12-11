import Langlands.Covering.CentralCoverConstantTermHeightBound
import Langlands.Covering.CentralCoverNormOneCuspidalPairing
import Langlands.Covering.CentralCoverPullbackRestriction
import Langlands.Global.AdelicHeightMinimumLeviRestriction

/-! # Scalar Levi pairings of covering constant terms -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped Classical CategoryTheory.MonObj ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine U.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P) [IsClosedImmersion (iU ≫ p).hom.hom.left]
  (jU : parabolicUnipotentImage F p iU →* E)

local notation "q" => (l ≫ p)
local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G q)
local notation "E₁" => CoverPullback π j
local notation "aM" => coverPullbackToAmbient π j
local notation "πM" => coverPullbackProjection π j
local notation "σM" => coverPullbackRationalLift q hσ
local notation "hσM" => isRationalLift_coverPullback q hσ
local notation "Q₁" => CoverNormOneRationalQuotient hσM
local notation "rad" => (iU ≫ p)
local notation "lift" => coverRepresentedRadicalLift iU jU

/-- Take the radical constant term and pair its right translate on the norm-one
quotient of the induced covering of the Levi. -/
def coverLeviConstantTermPairingIntegrand (ψ : E₁ → ℂ) (t : E) (f : E → ℂ)
    (x : Q₁) : ℂ :=
  coverNormOnePairingIntegrand hσM
    (coverPullbackRestriction q t (coverSubgroupConstantTerm rad lift f)) ψ 1 x

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (R : ℝ) (L : Subgroup E)

local notation "V" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
local notation "hπM" => coverPullback q hπ
local notation "measure" => coverNormOneQuotientMeasure hπM hσM
local notation "height" => adelicHeight F G rho
local notation "heightM" => adelicHeight F M (rho.restrict q)

/-- A rapidly decreasing norm-one test on the Levi gives a continuous scalar
functional on the ambient uniform-growth space. -/
def CoverLeviConstantTermPairingStatement : Prop :=
  IsUnipotentLift π σ _ jU → IsConnectedReductive M →
  LeviSubgroup.IsGeometricUnipotentRadical iU → 0 ≤ R →
  ∀ (S : Set E₁),
    (∀ x : coverNormOneSubgroup πM,
      ∃ r : rationalNormOneSubgroup F M, (coverNormOneRationalLift hσM r * x).val ∈ S) →
    ∀ (ψ : E₁ → ℂ), Continuous ψ → IsLeftInvariantUnder (MonoidHom.range σM) ψ →
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖ψ x‖ * heightM (πM x) ^ m ≤ C) →
      ∀ t : E, ∃ T : V →L[ℂ] ℂ, ∀ f : V,
        let quotientMeasure := measure
        let integrand := coverLeviConstantTermPairingIntegrand hσ iU l jU ψ t (value f)
        Integrable integrand quotientMeasure ∧ T f = ∫ x, integrand x ∂quotientMeasure

/-- The scalar pairing also acts on growth spaces with a negative exponent. -/
def CoverLeviConstantTermPairingAnyExponentStatement : Prop :=
  IsUnipotentLift π σ _ jU → IsConnectedReductive M →
  LeviSubgroup.IsGeometricUnipotentRadical iU →
  ∀ (S : Set E₁),
    (∀ x : coverNormOneSubgroup πM,
      ∃ r : rationalNormOneSubgroup F M, (coverNormOneRationalLift hσM r * x).val ∈ S) →
    ∀ (ψ : E₁ → ℂ), Continuous ψ → IsLeftInvariantUnder (MonoidHom.range σM) ψ →
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖ψ x‖ * heightM (πM x) ^ m ≤ C) →
      ∀ t : E, ∃ T : V →L[ℂ] ℂ, ∀ f : V,
        let quotientMeasure := measure
        let integrand := coverLeviConstantTermPairingIntegrand hσ iU l jU ψ t (value f)
        Integrable integrand quotientMeasure ∧ T f = ∫ x, integrand x ∂quotientMeasure

set_option maxHeartbeats 1300000 in
theorem coverLeviConstantTermPairing_anyExponent :
    CoverLeviConstantTermPairingAnyExponentStatement hπ hσ iU l jU rho hN hrho hsmooth hcalc R L := by
  intro hjU hM hU S hS ψ hψ hψInv hDecay t
  let hj := isUnipotentLift_coverRepresentedRadicalLift iU jU hjU
  let radRange := SubgroupFunctor.range rad
  let Qrad := AdelicSubgroupPoints.RationalQuotient F G radRange
  let hQrad : CompactSpace Qrad := by
    let h := hU.isGeometricUnipotentRadical
    exact AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F rad h.2.1
      h.2.2.1 h.2.2.2.1
  let := hQrad
  let hRat (f : V) := (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.1
  let hCont (f : V) := (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.1
  let ct (f : V) := coverSubgroupConstantTerm rad lift (value f)
  have hCtCont (f : V) : Continuous (ct f) := by
    have hInv (r : AdelicSubgroupPoints.rationalSubgroup F G radRange) (x : E) :
        value f (lift r.val * x) = value f x := by
      have hr : r.val.val ∈ AdelicGroupPoints.rationalSubgroup F G := by
        obtain ⟨b, hb⟩ := r.property
        exact ⟨b.val, congrArg Subtype.val hb⟩
      rw [hj.rational r.val hr]
      exact hRat f _ ⟨_, rfl⟩ _
    exact (coverConstantTermContinuity F G U rad hQrad E lift hj.continuous
      (value f) (hCont f) hInv).1
  let fiber (f : V) := coverPullbackRestriction (π := π) q t (ct f)
  have hFiberCont (f : V) : Continuous (fiber f) :=
    (hCtCont f).comp ((continuous_coverPullbackToAmbient π j).mul continuous_const)
  have hFiberInv (f : V) : IsLeftInvariantUnder (MonoidHom.range σM) (fiber f) := by
    rintro _ ⟨r, rfl⟩ x
    change ct f (aM (σM r * x) * t) = ct f (aM x * t)
    rw [map_mul, coverPullbackToAmbient_rationalLift, mul_assoc]
    apply coverParabolicConstantTermInvariance hπ hσ iU l jU hjU hU (value f) (hCont f) (hRat f)
    apply (le_sup_right :
      ((parabolicLeviRationalImage F p l).subgroupOf (AdelicGroupPoints.rationalSubgroup F G)).map σ
        ≤ parabolicCoverSubgroup σ iU l jU)
    refine ⟨coverPullbackRationalMap q r, ?_, rfl⟩
    change (coverPullbackRationalMap q r).val ∈ parabolicLeviRationalImage F p l
    obtain ⟨y, hy⟩ := r.property
    exact ⟨y, congrArg (AdelicGroupPoints.map F M G q) hy⟩
  have hHeight (x : E₁) : height (π (aM x)) = heightM (πM x) := by
    rw [coverPullback_commutes]
    change height (AdelicGroupPoints.map F M G q (πM x)) = _
    simp only [adelicHeight, adelicMatrix_restrict]
  let derivative := weightedDerivativeCLM hsmooth hcalc rho π σ hN hrho R L hπ.isCoveringMap 1
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  let scale : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hscale : 0 < scale := pow_pos (by exact_mod_cast hN) _
  let factor := scale ^ (-R)
  have hfactor : 0 ≤ factor := (Real.rpow_pos_of_pos hscale _).le
  have h₀ (x : AdelicGroupPoints F G) : 0 ≤ height x :=
    zero_le_one.trans (one_le_adelicHeight F G rho hN x)
  have hPower (x : AdelicGroupPoints F G) : adelicSourceNorm F G rho x ^ R ≤ factor * height x ^ R' := by
    have hsource : adelicSourceNorm F G rho x = height x / scale := by
      apply (eq_div_iff hscale.ne').mpr
      rw [adelicHeight_eq_scalar_mul_sourceNorm]
      exact mul_comm _ _
    rw [hsource, Real.div_rpow (h₀ x) hscale.le, div_eq_mul_inv, ← Real.rpow_neg hscale.le, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_adelicHeight F G rho hN x) (le_max_left _ _)) hfactor
  have hPoint (f : V) (x : E) : ‖value f x‖ ≤ (‖derivative f‖ * factor) * height (π x) ^ R' := by
    have hPos := adelicSourceNorm_pos F G rho hN (π x)
    have hPow := Real.rpow_pos_of_pos hPos R
    rw [toFun_apply_eq_weight_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPow,
      mul_comm, mul_assoc]
    exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero (derivative f) x)
      (hPower _) hPow.le (norm_nonneg _)
  obtain ⟨A, hA, hBoundCt⟩ := coverConstantTermHeightBound rad rho hQrad hN lift hj R' hR'
  let T₀ := factor * A * height (π t) ^ R'
  have hT₀ : 0 ≤ T₀ := mul_nonneg (mul_nonneg hfactor hA.le) (Real.rpow_nonneg (h₀ _) _)
  have hBoundFiber (f : V) (x : E₁) : ‖fiber f x‖ ≤ ‖derivative f‖ * T₀ * heightM (πM x) ^ R' := by
    change ‖ct f (aM x * t)‖ ≤ _
    calc
      _ ≤ (‖derivative f‖ * factor) * A * height (π (aM x * t)) ^ R' :=
        hBoundCt (value f) (hRat f) _ (mul_nonneg (norm_nonneg _) hfactor) (hPoint f) _
      _ ≤ (‖derivative f‖ * factor) * A * (height (π (aM x)) * height (π t)) ^ R' := by
        rw [map_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (h₀ _) (adelicHeight_mul_le F G rho hN _ _) hR')
          (mul_nonneg (mul_nonneg (norm_nonneg _) hfactor) hA.le)
      _ = _ := by
        rw [Real.mul_rpow (h₀ _) (h₀ _), hHeight]
        unfold T₀
        ring
  let integrand (f : V) := coverLeviConstantTermPairingIntegrand hσ iU l jU ψ t (value f)
  have hIntegrandCont (f : V) : Continuous (integrand f) := by
    change Continuous (fun x : Q₁ => coverNormOnePairingIntegrand hσM (fiber f) ψ 1 x)
    have hJoint : Continuous (fun p : Q₁ × E₁ =>
        coverNormOnePairingIntegrand hσM (fiber f) ψ p.2 p.1) :=
      continuous_coverNormOnePairingIntegrand (π := πM) (σ := σM) (f := fiber f) (ψ := ψ)
        hσM (hFiberCont f) hψ (hFiberInv f) hψInv
    have hPoint : Continuous (fun x : Q₁ => (x, (1 : E₁))) :=
      continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using hJoint.comp hPoint
  obtain ⟨B, hB, hBoundIntegral⟩ :=
    exists_bound_coverNormOnePairingIntegrand (π := πM) (σ := σM)
      hπM hσM (rho.restrict q) hN S hS hψInv hDecay
      (isCompact_singleton (x := (1 : E₁))) hR'
  have hEst (f : V) (x : Q₁) : ‖integrand f x‖ ≤ T₀ * B * ‖derivative f‖ := by
    change ‖coverNormOnePairingIntegrand hσM (fiber f) ψ 1 x‖ ≤ _
    refine (hBoundIntegral (fiber f) (hFiberInv f) _ (mul_nonneg (norm_nonneg _) hT₀)
      (hBoundFiber f) x 1 (mem_singleton 1)).trans_eq ?_
    ac_rfl
  let := borelSpace_coverNormOneRationalQuotient hπM hσM
  let := (coverNormOneQuotientMeasure_spec hπM hσM).2.2 hM
  have hint (f : V) : Integrable (integrand f) measure :=
    (integrable_const (T₀ * B * ‖derivative f‖)).mono' (hIntegrandCont f).aestronglyMeasurable
      (Eventually.of_forall (hEst f))
  let eval (x : Q₁) := UniformGrowthFrechetSpace.constantTermEvaluation rad hsmooth hcalc rho hN hrho
    R L hπ.isCoveringMap hj (aM (Quotient.out x : coverNormOneSubgroup πM).val * t)
  have hEval (f : V) (x : Q₁) : integrand f x =
      eval x f * starRingEnd ℂ (ψ (Quotient.out x : coverNormOneSubgroup πM).val) := by
    simp only [integrand, coverLeviConstantTermPairingIntegrand, coverNormOnePairingIntegrand,
      coverNormOneRationalRestriction, mul_one, coverPullbackRestriction_apply, eval,
      UniformGrowthFrechetSpace.constantTermEvaluation_apply]
  let linear : V →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, integrand f x ∂measure
      map_add' f g := by
        rw [← integral_add (hint f) (hint g)]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by simp only [hEval, map_add, add_mul]
      map_smul' c f := by
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by simp only [hEval, map_smul, smul_eq_mul, mul_assoc] }
  let C := max (T₀ * B * (measure).real univ) 1
  have hC : 0 < C := one_pos.trans_le (le_max_right _ _)
  have hnorm (f : V) : ‖linear f‖ ≤ C * ‖derivative f‖ := by
    change ‖∫ x, integrand f x ∂measure‖ ≤ _
    calc
      _ ≤ T₀ * B * ‖derivative f‖ * (measure).real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall (hEst f))
      _ = (T₀ * B * (measure).real univ) * ‖derivative f‖ := by ring
      _ ≤ C * ‖derivative f‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨{ linear with cont := ?_ }, fun f => ⟨hint f, rfl⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro f
  change Tendsto linear (𝓝 f) (𝓝 (linear f))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnear : ∀ᶠ g in 𝓝 f, dist (derivative g) (derivative f) < ε / C :=
    Metric.tendsto_nhds.mp derivative.continuous.continuousAt _ (div_pos hε hC)
  filter_upwards [hnear] with g hg
  rw [dist_eq_norm, ← map_sub] at hg ⊢
  calc
    ‖linear (g - f)‖ ≤ C * ‖derivative (g - f)‖ := hnorm _
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hg hC
    _ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hC.ne']

theorem coverLeviConstantTermPairing :
    CoverLeviConstantTermPairingStatement hπ hσ iU l jU rho hN hrho hsmooth hcalc R L := by
  intro hjU hM hU _
  exact coverLeviConstantTermPairing_anyExponent hπ hσ iU l jU rho hN hrho hsmooth hcalc R L hjU hM hU

end Langlands.Covering.CentralCover
