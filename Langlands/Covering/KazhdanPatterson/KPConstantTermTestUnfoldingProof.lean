import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Covering.KazhdanPatterson.KPBlockAverageIntegral
import Langlands.Covering.KazhdanPatterson.KPBlockConstantTermCuspidalStepInputs
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Global.EisensteinConstantTerm.QuotientUnfolding

/-! # Unfolding the constant-term test pairing -/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory NumberField Set _root_.Topology
open Langlands.GeneralLinear Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped ENNReal Pointwise

attribute [local instance] trivialCoefficientAction

universe u w

private theorem unique_lifted_coset_rep {K : Type u} [Field K] {r : ℕ} {E : Type*} [Group E]
    {σ : RationalGL K r →* E} (hσ : Injective σ) (P : BlockShape r) (g : E) (hg : g ∈ σ.range) :
    ∃! c : RationalParabolicCosets K P, g * (σ c.out)⁻¹ ∈ (P.parabolic K).map σ := by
  obtain ⟨γ, rfl⟩ := hg
  let c : RationalParabolicCosets K P := Quotient.mk _ γ
  have hrep (d : RationalParabolicCosets K P) :
      σ γ * (σ d.out)⁻¹ ∈ (P.parabolic K).map σ ↔ d = c := by
    rw [← map_inv, ← map_mul]
    constructor
    · rintro ⟨δ, hδ, he⟩
      have hmem : γ * d.out⁻¹ ∈ P.parabolic K := hσ he ▸ hδ
      have hd : Quotient.mk _ d.out = c :=
        Quotient.sound (QuotientGroup.rightRel_apply.mpr hmem)
      exact (Quotient.out_eq d).symm.trans hd
    · rintro rfl
      exact ⟨_, QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := QuotientGroup.rightRel _) γ),
        rfl⟩
  exact ⟨c, (hrep c).2 rfl, fun d hd => (hrep d).1 hd⟩

private theorem eq_zero_of_nonneg_integral_on_domain {E : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsHaarMeasure] {Λ : Subgroup E} [Countable Λ] {S : Set E}
    (hS : IsFundamentalDomain Λ S μ) {f : E → ℝ} (hf : Continuous f) (hnn : 0 ≤ f)
    (hinv : ∀ l : Λ, ∀ g, f (l * g) = f g) (hint : IntegrableOn f S μ)
    (hzero : ∫ g in S, f g ∂μ = 0) : f = 0 := by
  have hAE := (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero
  let R (g : E) := ENNReal.ofReal (f g)
  have hRS : ∫⁻ g in S, R g ∂μ = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (hAE.mono fun g hg => by simp [R, hg])
  have hR : ∫⁻ g, R g ∂μ = 0 := by
    rw [hS.lintegral_eq_tsum'']
    have hpart (l : Λ) : (∫⁻ g in S, R (l • g) ∂μ) = 0 := by
      have hmul (g : E) : f (l • g) = f g := hinv l g
      simpa only [R, hmul] using hRS
    simp only [hpart, tsum_zero]
  have hRAE : R =ᵐ[μ] 0 := (lintegral_eq_zero_iff hf.measurable.ennreal_ofReal).mp hR
  exact (Continuous.ae_eq_iff_eq μ hf continuous_const).mp (hRAE.mono fun g hg =>
    (hnn g).antisymm' (ENNReal.ofReal_eq_zero.mp hg))

set_option maxHeartbeats 1200000 in
/-- The vanishing test pairing, unfolded and averaged along the cuts of the parabolic, implies
pointwise vanishing of the constant term times the cutoff. -/
theorem kpConstantTermTestUnfolding : KPConstantTermTestUnfoldingStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D _ _ hOpen hπ hA σ hσ ε φ P b
  let E := D.cocycle.Extension
  letI : TopologicalSpace E := D.adelicTopology
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  intro hφ _hbcont _hbsupp hb hχ μ hμ F hF hdec hpair
  letI : μ.IsHaarMeasure := hμ
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let χ := kpConstantTermTest D hOpen hπ hA σ hσ P φ b
  let Λ := (P.parabolic K).map σ
  let Γ := σ.range
  let ρ (c : RationalParabolicCosets K P) := σ c.out
  have hφinv : ∀ γ g, φ (σ γ * g) = φ g := hφ.2.2.1
  have hχinv : ∀ γ ∈ P.parabolic K, ∀ g, χ (σ γ * g) = χ g := hχ.2.1
  have : Countable K := numberField_countable K
  letI : Countable (RationalGL K r) := inferInstance
  have : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    GroupScheme.GeneralLinear.smoothStatement (Fin r) (CommRingCat.of K)
  have hcover := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  letI : T2Space E := hcover.t2Space
  letI : LocallyCompactSpace E := hcover.locallyCompactSpace
  letI : SecondCountableTopology E := hcover.secondCountableTopology
  have hΓ : IsDiscrete (Γ : Set E) := by
    have hd := Covering.CentralCover.rationalLift_discreteTopology hcover
      (isRationalLift_kpCoverRationalLift D σ hσ)
    simpa only [Γ, range_kpCoverRationalLift D σ] using SetLike.isDiscrete_iff_discreteTopology.mpr hd
  letI : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ hΓ
  have hΛΓ : Λ ≤ Γ := by
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨γ, rfl⟩
  letI : Countable Λ := (Subgroup.inclusion_injective hΛΓ).countable
  let T := LeftCosetSpace.fundamentalDomain Γ hΓ
  have hTm : MeasurableSet T := LeftCosetSpace.measurableSet_fundamentalDomain Γ hΓ
  have hT := LeftCosetSpace.fundamentalDomain_unique Γ hΓ
  have hTfd : IsFundamentalDomain Γ T μ := LeftCosetSpace.isFundamentalDomain Γ hΓ μ
  have hσinj : Injective σ := fun a b hab =>
    AdelicGL.rational_injective K r ((hσ a).symm.trans ((congrArg p hab).trans (hσ b)))
  have hρΓ (c : RationalParabolicCosets K P) : ρ c ∈ Γ := ⟨c.out, rfl⟩
  have hρ (g : E) (hg : g ∈ Γ) : ∃! c, g * (ρ c)⁻¹ ∈ Λ := unique_lifted_coset_rep hσinj P g hg
  let S : Set E := ⋃ c, ρ c • T
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun c => hTm.const_smul (ρ c)
  have hS : ∀ g : E, ∃! l : Λ, (l : E) * g ∈ S :=
    RankinSelbergGlobal.Unfolding.existsUnique_mem_iUnion_smul hΛΓ hT ρ hρΓ hρ
  have hSfd : IsFundamentalDomain Λ S μ := IsFundamentalDomain.mk' hSm.nullMeasurableSet hS

  -- The identity derivative supplies the growth bound for the unfolded integrand.
  obtain ⟨N, hN⟩ := hφ.2.2.2.2.2.2
  obtain ⟨C, hC, hCb⟩ := hN 1
  have hone : envelopingDerivative p 1 φ = φ := by
    funext g
    obtain ⟨h, hh⟩ := hφ.2.2.2.2.1 g
    rw [envelopingDerivative_eq_of_slice (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) 1 hh,
      ArchimedeanGL.envelopingAction_one]
    have heq := (mem_of_mem_nhds hh) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
    simpa only [mul_one] using heq.symm
  have hbound (g : E) : ‖φ g‖ ≤ C * AdelicMatrixHeight.height K r (p g) ^ N := by
    have hg := hCb g
    change ‖envelopingDerivative p 1 φ g‖ ≤ _ at hg
    rwa [hone] at hg

  let f : E → ℂ := φ * χ
  have hfcont : Continuous f := hφ.1.mul hχ.1
  have hfinv : ∀ l : Λ, ∀ g : E, f (l * g) = f g := by
    rintro ⟨_, γ, hγ, rfl⟩ g
    change φ (σ γ * g) * χ (σ γ * g) = φ g * χ g
    rw [hφinv, hχinv γ hγ]
  let M (g : E) := ∑' c, ‖f (ρ c * g)‖ₑ
  have hMΓ (γ : Γ) (g : E) : M (γ • g) = M g := by
    rcases γ with ⟨_, γ, rfl⟩
    change (∑' c, ‖f (ρ c * (σ γ * g))‖ₑ) = ∑' c, ‖f (ρ c * g)‖ₑ
    conv_rhs => rw [← (rationalParabolicCosetsMulRight (K := K) (B := P) γ).tsum_eq]
    refine tsum_congr fun c => ?_
    induction c using Quotient.inductionOn' with
    | h a =>
      change ‖f (σ (Quotient.out (Quotient.mk (QuotientGroup.rightRel (P.parabolic K)) a)) *
          (σ γ * g))‖ₑ =
        ‖f (σ (Quotient.out (Quotient.mk (QuotientGroup.rightRel (P.parabolic K)) (a * γ))) * g)‖ₑ
      have hfP (δ : RationalGL K r) (hδ : δ ∈ P.parabolic K) (x : E) :
          f (σ δ * x) = f x := hfinv ⟨_, δ, hδ, rfl⟩ x
      rw [genuineEisensteinSeries_term_eq hfP, genuineEisensteinSeries_term_eq hfP,
        map_mul, mul_assoc]
  have hMbound (g : E) : M g ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (AdelicMatrixHeight.height K r (p g) ^ N) *
        ∑' c : RationalParabolicCosets K P, ‖χ (ρ c * g)‖ₑ) := by
    have hM : M g = ‖φ g‖ₑ * ∑' c : RationalParabolicCosets K P, ‖χ (ρ c * g)‖ₑ := by
      change (∑' c : RationalParabolicCosets K P, ‖φ (σ c.out * g) * χ (σ c.out * g)‖ₑ) = _
      simp only [ρ, hφinv, enorm_mul, ENNReal.tsum_mul_left]
    rw [hM, ← mul_assoc, ← ENNReal.ofReal_mul hC, ← ofReal_norm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound g)) _
  have hMfin : (∫⁻ g in T, M g ∂μ) ≠ ∞ := by
    rw [← hF.setLIntegral_eq hTfd M hMΓ]
    apply ne_of_lt
    refine (lintegral_mono hMbound).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hdec N)
  have hpairT : (∫ g in T, φ g * genuineEisensteinSeries σ P χ g ∂μ) = 0 := by
    rw [← hF.setIntegral_eq hTfd (f := fun g => φ g * genuineEisensteinSeries σ P χ g) (by
      rintro ⟨_, γ, rfl⟩ g
      change φ (σ γ * g) * genuineEisensteinSeries σ P χ (σ γ * g) = _
      rw [hφinv, genuineEisensteinSeries_rational_mul hχinv])]
    exact hpair
  obtain ⟨hint, -, heq⟩ := EisensteinConstantTerm.integral_unfold μ hTm hT ρ hρΓ hρ
    hfcont.measurable hfinv hMfin
  have hfint : IntegrableOn f S μ :=
    (RankinSelbergGlobal.Unfolding.integrable_out_iff Λ hfcont.measurable hfinv μ S).mp hint
  have hfzero : (∫ g in S, f g ∂μ) = 0 := by
    rw [← RankinSelbergGlobal.Unfolding.integral_out_eq Λ hfcont.measurable hfinv μ S, heq]
    have hseries (g : E) : (∑' c, f (ρ c * g)) = φ g * genuineEisensteinSeries σ P χ g := by
      change (∑' c : RationalParabolicCosets K P, φ (σ c.out * g) * χ (σ c.out * g)) = _
      simp only [hφinv, tsum_mul_left, genuineEisensteinSeries]
    simpa only [hseries] using hpairT

  -- Move the constant-term fold through the pairing one cut at a time.
  let step (ψ : E → ℂ) (k : Fin r) : E → ℂ :=
    if IsCutStep P (k : ℕ) then blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) ψ else ψ
  let good (ψ : E → ℂ) : Prop :=
    Continuous (ψ * χ) ∧ (∀ l : Λ, ∀ g, (ψ * χ) (l * g) = (ψ * χ) g) ∧
      IntegrableOn (ψ * χ) S μ ∧ ∫ g in S, (ψ * χ) g ∂μ = 0
  have hstep (ψ : E → ℂ) (k : Fin r) (hψ : good ψ) : good (step ψ k) := by
    by_cases hk : IsCutStep P (k : ℕ)
    · let u := U.lift (Nat.sub_add_cancel k.isLt.le)
      have hχk (X : AdelicBlockUnipotent K (r - k) k) (g : E) : χ (u X * g) = χ g :=
        hχ.2.2.1 _ X (lift_mem_unipotentSubgroup_of_cutStep (U := U) hk X) g
      have hcomm : blockUnipotentAverage u (ψ * χ) = blockUnipotentAverage u ψ * χ := by
        funext g
        simp only [blockUnipotentAverage, constantTermIntegrand, Pi.mul_apply, hχk, integral_mul_const]
      obtain ⟨hc, hi, hint, hI⟩ := blockUnipotentAverage_preserves_integral (U := U) (P := P)
        (Nat.pos_of_neZero n) (kpNumberFieldAdelicProjection_ker_le_center D)
        (fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z (MonoidHom.mem_ker.mp hz))
        μ hSm hS hk hψ.1 hψ.2.1 hψ.2.2.1
      change Continuous (blockUnipotentAverage u (ψ * χ)) at hc
      change ∀ l : Λ, ∀ g, blockUnipotentAverage u (ψ * χ) (l * g) =
        blockUnipotentAverage u (ψ * χ) g at hi
      change IntegrableOn (blockUnipotentAverage u (ψ * χ)) S μ at hint
      change (∫ g in S, blockUnipotentAverage u (ψ * χ) g ∂μ) = ∫ g in S, (ψ * χ) g ∂μ at hI
      rw [hcomm] at hc hi hint hI
      simpa only [step, ite_eq_left hk] using
        (show good (blockUnipotentAverage u ψ) from ⟨hc, hi, hint, hI.trans hψ.2.2.2⟩)
    · simpa only [step, ite_eq_right hk] using hψ
  have hfold (ks : List (Fin r)) (ψ : E → ℂ) (hψ : good ψ) : good (ks.foldl step ψ) := by
    induction ks generalizing ψ with
    | nil => exact hψ
    | cons k ks ih => exact ih _ (hstep ψ k hψ)
  let Φ := blockConstantTerm U P φ
  have hΦ : good Φ := hfold (List.finRange r) φ ⟨hfcont, hfinv, hfint, hfzero⟩

  let R (g : E) := ((Φ * χ) g).re
  have hR (g : E) : R g = Complex.normSq (Φ g) * b (blockLogHeight P (p g)) := by
    change (Φ g * (starRingEnd ℂ (Φ g) * (b (blockLogHeight P (p g)) : ℂ))).re = _
    rw [← mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnn : 0 ≤ R := fun g => by
    rw [hR]
    exact mul_nonneg (Complex.normSq_nonneg _) (hb _)
  have hRcont : Continuous R := Complex.continuous_re.comp hΦ.1
  have hRint : IntegrableOn R S μ := (Complex.reCLM.integrable_comp hΦ.2.2.1)
  have hRzero : (∫ g in S, R g ∂μ) = 0 := by
    change (∫ g in S, RCLike.re ((Φ * χ) g) ∂μ) = 0
    rw [integral_re hΦ.2.2.1, hΦ.2.2.2, RCLike.zero_re]
  have hRinv (l : Λ) (g : E) : R (l * g) = R g := congrArg Complex.re (hΦ.2.1 l g)
  have hRall := eq_zero_of_nonneg_integral_on_domain hSfd hRcont hnn hRinv hRint hRzero
  intro e
  have he : R e = 0 := congrFun hRall e
  rw [hR] at he
  change Φ e * (b (blockLogHeight P (p e)) : ℂ) = 0
  rcases mul_eq_zero.mp he with hz | hz
  · rw [Complex.normSq_eq_zero.mp hz, zero_mul]
  · rw [hz, Complex.ofReal_zero, mul_zero]

end Langlands.KazhdanPatterson
