import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy
import Langlands.Covering.CentralCoverCuspidalTestEvaluation
import Langlands.Global.AdelicEisensteinCompactContinuationComparison

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {Q J : StandardIndex F G fam.i fam.ν}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jQ : parabolicUnipotentImage F (fam.p Q) (fam.iU Q) →* E}
  (hjQ : IsUnipotentLift π σ _ jQ)
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjJ : IsUnipotentLift π σ _ jJ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p Q) K)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineU StandardParabolicFamily.closedU StandardParabolicFamily.isClosedImmersion_p

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "σL" => coverPullbackRationalLift qL hσ
local notation "aL" => coverPullbackToAmbient π iL
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) (isRationalLift_coverPullback qL hσ)
local notation "pair" => coverLeviTestPairing fam J hπ hσ
local notation "integrand" => coverLeviTestIntegrand fam J hσ
local notation "rad" => (fam.iU J ≫ fam.p J)
local notation "CT" => coverSubgroupConstantTerm rad jJ
local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range rad)
local notation "Γ" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range rad)
local notation "Qr" => AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range rad)
local notation "mR" => AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range rad)

include hjJ hN in
set_option maxHeartbeats 1300000 in
private theorem inducingConstantTerm_estimates (f : E → ℂ) (hf : Continuous f)
    (hfG : HasModerateGrowth rho π f) (hfR : ∀ r₀ : Γ, ∀ e, f (jJ r₀.val * e) = f e) :
    Continuous (CT f) ∧ HasModerateGrowth rho π (CT f) ∧
      ∀ e, Integrable (fun x : Qr => f (jJ x.out * e)) mR := by
  let hc := AdelicSubgroupPoints.isClosed_adelicPoints_range F G rad
  let : IsClosed (Vₐ : Set (AdelicGroupPoints F G)) := hc
  let : LocallyCompactSpace Vₐ := hc.locallyCompactSpace
  let : CompactSpace Qr := fam.compactSpace_radicalRationalQuotient J
  let : BorelSpace Qr := AdelicSubgroupPoints.rationalQuotientBorelSpace F G _
  let : IsProbabilityMeasure mR := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
  let f₀ (e : E) (u : Vₐ) := f (jJ u * e)
  have hInv (e : E) (r₀ : Γ) (u : Vₐ) : f₀ e (r₀.val * u) = f₀ e u := by
    change f (jJ (r₀.val * u) * e) = f (jJ u * e)
    rw [map_mul, mul_assoc, hfR r₀]
  let avg (e : E) := LeftCosetSpace.lift Γ (f₀ e) (hInv e)
  have hOut (e : E) : (fun x : Qr => f (jJ x.out * e)) = avg e :=
    RankinSelbergGlobal.Unfolding.out_eq_lift Γ (f₀ e) (hInv e)
  have hint (e : E) : Integrable (fun x : Qr => f (jJ x.out * e)) mR := by
    rw [hOut e]
    exact (LeftCosetSpace.continuous_lift Γ (f₀ e) (hInv e)
      (hf.comp (hjJ.continuous.mul (continuous_const (y := e))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨(coverConstantTermContinuity F G (fam.U J) rad (fam.compactSpace_radicalRationalQuotient J)
    E jJ hjJ.continuous f hf hfR).1, ?_, hint⟩
  obtain ⟨C, R, hC, hR, hBd⟩ := (coverModerateGrowth_iff_heightBound rho hN f).mp hfG
  obtain ⟨S, hS, hRep⟩ := LeftCosetSpace.exists_isCompact_cover Γ
  obtain ⟨m, hm⟩ := exists_nat_adelicHeight_bound_of_isCompact F G rho hN
    (hS.image (continuous_subtype_val : Continuous ((↑) : Vₐ → AdelicGroupPoints F G)))
  let b : ℝ := 1 + m
  have hb : 0 < b := by positivity
  refine (coverModerateGrowth_iff_heightBound rho hN (CT f)).mpr
    ⟨C * b ^ R, R, mul_pos hC (Real.rpow_pos_of_pos hb _), hR, fun e => ?_⟩
  unfold coverSubgroupConstantTerm
  rw [hOut e]
  refine (norm_integral_le_of_norm_le_const (C := C * b ^ R * adelicHeight F G rho (π e) ^ R)
    (Filter.Eventually.of_forall fun x => ?_)).trans_eq (by simp [Measure.real_def])
  obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective Γ x
  obtain ⟨δ, hδ, hu⟩ := hRep u
  rw [← LeftCosetSpace.mk_subgroup_mul Γ ⟨δ, hδ⟩ u]
  let a := δ * u
  change ‖f (jJ a * e)‖ ≤ _
  have ha : adelicHeight F G rho a.val ≤ b := (hm ⟨a, hu, rfl⟩).trans (by dsimp [b]; linarith)
  have h₀ (g : AdelicGroupPoints F G) : 0 ≤ adelicHeight F G rho g :=
    zero_le_one.trans (one_le_adelicHeight F G rho hN g)
  calc
    _ ≤ C * adelicHeight F G rho (π (jJ a * e)) ^ R := hBd _
    _ ≤ C * (b * adelicHeight F G rho (π e)) ^ R := by
      rw [map_mul, hjJ.lift]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h₀ _) ((adelicHeight_mul_le F G rho hN _ _).trans
        (mul_le_mul_of_nonneg_right ha (h₀ _))) hR) hC.le
    _ = _ := by rw [Real.mul_rpow hb.le (h₀ _), mul_assoc]

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem integrand_parameterTwist (hJQ : J ≤ Q) (test : EL → ℂ) (f : E → ℂ)
    (lam : ComplexCharacterParameter F (fam.P Q)) (e : E) :
    integrand test e (parameterTwist hK π f lam) = hK.heightPower lam (π e) • integrand test e f := by
  funext x
  let m : coverNormOneSubgroup πL := Quotient.out x
  let m₀ : normOneSubgroup F ML := ⟨πL m.val, m.property⟩
  simp only [coverLeviTestIntegrand, LinearMap.coe_mk, AddHom.coe_mk, coverNormOnePairingIntegrand,
    coverNormOneRationalRestriction, mul_one, coverPullbackRestriction_apply, parameterTwist, Pi.smul_apply,
    smul_eq_mul]
  change f (aL m.val * e) * hK.heightPower lam (π (aL m.val * e)) * starRingEnd ℂ (test m.val) = _
  have hm : π (aL m.val * e) = map F ML G qL m₀.val * π e :=
    (map_mul π _ _).trans (congrArg (· * π e) (coverPullback_commutes π iL m.val))
  rw [hm, fam.heightPower_normOneLevi_mul Q J hK hJQ lam m₀ (π e)]
  ring

variable {n k : ℕ} (b : (Fin n → ℂ) →ₗ[ℂ] ComplexCharacterParameter F (fam.P Q))
  (D : Set (Fin n → ℂ)) (ψ : Fin k → E → ℂ) (coeff : Fin k → (Fin n → ℂ) → ℂ)

/-- The selected nested inducing term with meromorphic coefficients gives an
absolutely integrable meromorphic cuspidal test. -/
def CoverInducingTestContinuationStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hjQ
  have := hjJ
  have := hN
  IsOpen D → Dense D → (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (coeff i) D) →
  (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU Q) (fam.l Q) jQ)
    Kinf rho (ψ i)) →
  ∀ (H : Subgroup (InfiniteAdelicGroupPoints F ML)), CompactIwasawa.IsMaximalCompact H →
    ∀ test : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)) πL (σL).range H (rho.restrict qL) test →
      IsCoverCuspidal πL σL test →
    ∀ e : E, let rhs (s : Fin n → ℂ) := open Classical in
        if J ≤ Q then CT (parameterTwist hK π (∑ i, coeff i s • ψ i) (b s)) else 0
      IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => pair test (rhs s) e) D ∧
      ∀ s, Integrable (integrand test e (rhs s)) μL

/-- The continued inducing test is the weighted sum of the individual nested tests. -/
def CoverInducingTestContinuationFactorizedStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hjQ
  have := hjJ
  have := hN
  IsOpen D → Dense D → (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (coeff i) D) →
  (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU Q) (fam.l Q) jQ)
    Kinf rho (ψ i)) →
  ∀ (H : Subgroup (InfiniteAdelicGroupPoints F ML)), CompactIwasawa.IsMaximalCompact H →
    ∀ test : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)) πL (σL).range H (rho.restrict qL) test →
      IsCoverCuspidal πL σL test →
    ∀ e : E, let rhs (s : Fin n → ℂ) := open Classical in
        if J ≤ Q then CT (parameterTwist hK π (∑ i, coeff i s • ψ i) (b s)) else 0
      IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => pair test (rhs s) e) D ∧
      ∀ s, Integrable (integrand test e (rhs s)) μL ∧
        pair test (rhs s) e = ∑ i, coeff i s * pair test
          (coverNestedTestInput (π := π) hK (jJ := jJ) (ψ i) (b s)) e

set_option maxHeartbeats 2300000 in
theorem coverInducingTestContinuation_factorized : CoverInducingTestContinuationFactorizedStatement hπ hσ hjQ hjJ rho hN
    hsmooth hcalc Kinf hK b D ψ coeff := by
  intro hDo hDd hcoeff hψ H hH test htest hCusp e rhs
  classical
  by_cases hJQ : J ≤ Q
  swap
  · have hzero (s : Fin n → ℂ) : rhs s = 0 := by simp [rhs, hJQ]
    have hm : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (0 : (Fin n → ℂ) → ℂ) D :=
      isMeromorphicOn_zero_of_isOpen_dense hDo hDd
    refine ⟨hm.congr_domain (fun s _ => ?_), fun s => ⟨?_, ?_⟩⟩
    · simp [hzero, coverLeviTestPairing]
    · rw [hzero, map_zero]
      exact integrable_zero _ _ _
    · simp [hzero, coverNestedTestInput, hJQ, coverLeviTestPairing]
  have hRat (i : Fin k) (a : rationalSubgroup F G) (ha : a.val ∈ rationalImage F (fam.p J)) (x : E) :
      ψ i (σ a * x) = ψ i x := by
    apply (hψ i).1
    exact rationalLift_mem_parabolicCoverSubgroup hjQ (fam.isCompatible Q).levi (fam.isUnipotentRadical Q) a
      (rationalImage_le_of_range_le _ _ ((fam.le_iff_range_le J Q).mp hJQ) ha)
  have hΓ (i : Fin k) (a : Γ) (x : E) : ψ i (jJ a.val * x) = ψ i x := by
    have ha := rationalImage_comp_le (fam.iU J) (fam.p J) ((mem_rationalSubgroup_range_iff rad a.val).mp a.2)
    have hb := rationalImage_le_rationalSubgroup (fam.p J) ha
    rw [hjJ.rational _ hb]
    exact hRat i _ ha x
  have hCT (i : Fin k) := inducingConstantTerm_estimates hjJ rho hN (ψ i) (hψ i).2.1.1
    (hψ i).2.2.2.2 (hΓ i)
  have hint (i : Fin k) : Integrable (integrand test e (CT (ψ i))) μL :=
    coverLeviTestIntegrand_integrable_of_moderateGrowth hπ hσ rho hN (CT (ψ i)) (hCT i).1
      (coverSubgroupConstantTerm_rational_parabolic_mul hπ hσ (fam.iU J) (fam.isUnipotentRadical J)
        hjJ (hRat i)) (hCT i).2.1 hH test htest hCusp e
  have hCTsum (s : Fin n → ℂ) : CT (∑ i, coeff i s • ψ i) = ∑ i, coeff i s • CT (ψ i) := by
    funext x
    unfold coverSubgroupConstantTerm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ (fun i _ => ((hCT i).2.2 x).const_mul _)]
    simp only [integral_const_mul]
  have hFac (s : Fin n → ℂ) : integrand test e (rhs s) =
      hK.heightPower (b s) (π e) • ∑ i, coeff i s • integrand test e (CT (ψ i)) := by
    simp only [rhs, hJQ, ite_true, coverSubgroupConstantTerm_parameterTwist_of_le hjJ hK hJQ,
      integrand_parameterTwist hσ hK hJQ, hCTsum, map_sum, map_smul]
  have hSum (s : Fin n → ℂ) : Integrable (∑ i, coeff i s • integrand test e (CT (ψ i))) μL :=
    integrable_finsetSum' Finset.univ fun i _ => (hint i).smul (coeff i s)
  have hEval (s : Fin n → ℂ) : pair test (rhs s) e = hK.heightPower (b s) (π e) *
      ∑ i, coeff i s * pair test (CT (ψ i)) e := by
    unfold coverLeviTestPairing
    rw [hFac]
    simp only [Pi.smul_apply, Finset.sum_apply]
    have hInt := integral_finsetSum Finset.univ
      (f := fun i x => coeff i s • integrand test e (CT (ψ i)) x) (fun i _ => (hint i).smul (coeff i s))
    rw [integral_smul, hInt]
    simp only [smul_eq_mul, integral_const_mul]
  refine ⟨?_, fun s => ⟨hFac s ▸ (hSum s).smul _, ?_⟩⟩
  swap
  · rw [hEval s, Finset.mul_sum]
    simp only [coverNestedTestInput_pairing_eq hπ hσ hjJ hK, hJQ, ite_true]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm₁ : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => hK.heightPower (b s) (π e)) D :=
    isMeromorphicOn_exp_parameterPairing b (hK.height (π e)) hDo hDd
  have hm₂ (i : Fin k) : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => coeff i s * pair test (CT (ψ i)) e) D := by
    have hh := (hcoeff i).mul (isMeromorphicOn_const (E := Fin n → ℂ) (pair test (CT (ψ i)) e))
    rw [inter_univ] at hh
    exact hh
  have hm : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ)
      ((fun s => hK.heightPower (b s) (π e)) * ∑ i, fun s => coeff i s * pair test (CT (ψ i)) e) D := by
    have hh := hm₁.mul (IsMeromorphicOn.sum Finset.univ hDo hDd (fun i _ => hm₂ i))
    rwa [inter_self] at hh
  exact hm.congr_domain fun s _ => by simpa only [Pi.mul_apply, Finset.sum_apply] using hEval s

theorem coverInducingTestContinuation : CoverInducingTestContinuationStatement hπ hσ hjQ hjJ rho hN
    hsmooth hcalc Kinf hK b D ψ coeff := by
  intro hDo hDd hcoeff hψ H hH test htest hCusp e
  obtain ⟨hm, hInt⟩ := coverInducingTestContinuation_factorized hπ hσ hjQ hjJ rho hN
    hsmooth hcalc Kinf hK b D ψ coeff hDo hDd hcoeff hψ H hH test htest hCusp e
  exact ⟨hm, fun s => (hInt s).1⟩

end Langlands.Covering.CentralCover
