import Langlands.Covering.KazhdanPatterson.KPRankOneContinuation

/-! # The outer integral of the rank-one composite -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit upperUnipotent)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits exponent torus)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

section Outer

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ}
  {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
  {μF : @MeasureTheory.Measure F (borel F)}
  (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
  (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ
local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpTransvectionPowerLift_simple_symm_zero (hn : (n : F) ≠ 0) (i : Fin s) :
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (0 : F) = 1 := by
  have h := kpTransvectionPowerLift_simple_symm_mul σ hn i 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h

/-- The scalar value of the unramified section of a test vector at the identity. -/
theorem KPPrincipalSeriesCharacter.scalarValue_unramifiedSection_testVector_one
    (X : KPPrincipalSeriesCharacter σ D ε) (f fN : letI := D.topology; (X.principalSeries hn).obj)
    (i : Fin s) (N : ℕ)
    (hfN : ∀ (m : T̃) (y : F), X.scalarValue hn fN ((m : σ.Extension) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) =
      if 𝒱 y ≤ 𝒱 (ϖ : F) ^ N then X.scalarValue hn f m else 0)
    (z : Fin (s + 1) → ℂˣ) :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
        (X.unramifiedSectionEquiv hϖ hn z fN) 1 = X.scalarValue hn f 1 := by
  have h := X.scalarValue_unramifiedSection_testVector hn hϖ f fN i N hfN z 1 0
  rw [kpTransvectionPowerLift_simple_symm_zero hn i, OneMemClass.coe_one, mul_one] at h
  rw [h, map_zero]
  simp [kpUnramifiedIwasawaMultiplier_one hϖ]

include hσ in
/-- **The outer integral.** If the composite of the canonical maps of `g₂` and `g₁` is
    `a` times the identity on the scalar functions of `X_z`, and `z ∘ s⁻¹` lies in the
    convergence chamber of the Weyl pullback, then `a = ε(g₁g₂)⁻¹ E_Q ∫ Φ`, where `Φ` is the
    outer integrand of the continuation. The outer integrand is integrable. -/
theorem kpRankOne_eq_integral_outer (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (X : KPPrincipalSeriesCharacter σ D ε) (i : Fin s) {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = permutation (s + 1) F (simpleSwap i))
    (h₂ : projection σ g₂ = permutation (s + 1) F (simpleSwap i))
    (f : letI := D.topology; (X.principalSeries hn).obj)
    (fN : ℕ → (letI := D.topology; (X.principalSeries hn).obj)) (N₀ : ℕ)
    (hfN : ∀ N, N₀ ≤ N → ∀ (m : T̃) (y : F), X.scalarValue hn (fN N) ((m : σ.Extension) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) =
      if 𝒱 y ≤ 𝒱 (ϖ : F) ^ N then X.scalarValue hn f m else 0)
    (hf1 : X.scalarValue hn f 1 ≠ 0)
    (R : Finset Fˣ) (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q)
    (hRne : R.Nonempty)
    (M : ℕ) (Nd : Fˣ → ℕ) (hNd : ∀ d ∈ R, N₀ ≤ Nd d ∧ (M : ℤ) = Nd d + ord hϖ d) (hM : N₀ ≤ M)
    (z : Fin (s + 1) → ℂˣ)
    (hzQ : (fun j => z ((simpleSwap i).symm j)) ∈
      kpUnramifiedConvergenceChamber hϖ (X.weylTwist h₂) H c hA hσ (simpleSwap i))
    (a : ℂ)
    (ha : ∀ u : (letI := D.topology;
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj),
      kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex (X.weylTwist h₂) h₁
          (fun j => z ((simpleSwap i).symm j))
          (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
            ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u)) =
        a • (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) :
    letI : MeasurableSpace F := borel F
    Integrable (kpRankOneOuterIntegrand ϖ hϖ n μF
        (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i.castSucc i.succ)
        (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
        (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M) μF ∧
    a = (ε.val (g₁ * g₂).left : ℂ)⁻¹ *
      kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ
        (fun j => z ((simpleSwap i).symm j)) i.castSucc i.succ) *
      ∫ t, kpRankOneOuterIntegrand ϖ hϖ n μF
        (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i.castSucc i.succ)
        (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
        (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M t ∂μF := by
  classical
  let _ : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have : BorelSpace F := ⟨rfl⟩
  set EQ := kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ
    (fun j => z ((simpleSwap i).symm j)) i.castSucc i.succ) with hEQ
  set Φ := kpRankOneOuterIntegrand ϖ hϖ n μF
    (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i.castSucc i.succ)
    (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
    (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M with hΦ
  -- the inner function for the level `N`
  let h : ℕ → σ.Extension → ℂ := fun N => kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
    ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
      (X.unramifiedSectionEquiv hϖ hn z (fN N)))
  -- the outer integral at level `N`
  have hlevel : ∀ N, N₀ ≤ N →
      Integrable (fun t => h N (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t))
        μF ∧
      a * X.scalarValue hn f 1 =
        EQ * ∫ t, h N (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t) ∂μF := by
    intro N hN
    obtain ⟨u', hu'⟩ := kpCanonicalScalarFamily_mem_range hex X h₂ z
      (X.unramifiedSectionEquiv hϖ hn z (fN N))
    obtain ⟨hint, hval⟩ := kpCanonicalScalarFamily_simpleSwap_eq_integral hμF hex (X.weylTwist h₂) i
      h₁ (fun j => z ((simpleSwap i).symm j)) hzQ u' 1
    have e1 := congrFun (ha (X.unramifiedSectionEquiv hϖ hn z (fN N))) 1
    rw [Pi.smul_apply, smul_eq_mul, X.scalarValue_unramifiedSection_testVector_one f (fN N) i N
      (hfN N hN) z] at e1
    simp only [mul_one, hu'] at hint hval
    refine ⟨hint, ?_⟩
    rw [← e1]
    exact hval
  -- substitution `t = d t'`
  have hdil : ∀ d ∈ R, Integrable (fun t => (absF (d : F) : ℂ) *
        h (Nd d) (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d : F) * t)))
        μF ∧
      a * X.scalarValue hn f 1 = EQ * ∫ t, (absF (d : F) : ℂ) *
        h (Nd d) (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d : F) * t))
          ∂μF := by
    intro d hd
    obtain ⟨hint, hval⟩ := hlevel (Nd d) (hNd d hd).1
    have hd0 : (d : F) ≠ 0 := d.ne_zero
    refine ⟨(integrable_comp_mul_left_residueAbs μF (d : F) hd0 hint).const_mul _, ?_⟩
    rw [hval, integral_const_mul, integral_comp_mul_left_residueAbs μF (d : F) hd0
      (fun x => h (Nd d) (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) x))]
    have hpos : ((absF (d : F) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ((LocalField.residueNormalizedAbsoluteValue F).pos hd0).ne'
    field_simp
  -- sum over the representatives
  have hsumint := integrable_finsetSum R (fun d hd => (hdil d hd).1)
  have hRcard : (R.card : ℂ) * (a * X.scalarValue hn f 1) = EQ * ∫ t, ∑ d ∈ R,
      (absF (d : F) : ℂ) * h (Nd d)
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d : F) * t)) ∂μF := by
    rw [integral_finsetSum _ (fun d hd => (hdil d hd).1), Finset.mul_sum, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun d hd => (hdil d hd).2)
  -- the continuation identifies the summed integrand with the outer integrand
  set C : ℂ := (ε.val (g₁ * g₂).left : ℂ)⁻¹ * ((R.card : ℂ) * X.scalarValue hn f 1) with hC
  have hC0 : C ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero _))
    (mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr hRne).ne') hf1)
  have hnull : μF {0} = 0 := measure_singleton_eq_zero hϖ μF 0
  have hae : ∀ᵐ t ∂μF, t ≠ (0 : F) := by
    rw [ae_iff]
    simpa using hnull
  have heq : (fun t => ∑ d ∈ R, (absF (d : F) : ℂ) * h (Nd d)
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d : F) * t))) =ᵐ[μF]
      fun t => C * Φ t := by
    filter_upwards [hae] with t ht
    have hcont := sum_kpCanonicalScalarFamily_dilate_eq_innerValue hμF hex hskew hrad X i h₁ h₂ f
      fN N₀ hfN hf1 R hR hRne M Nd hNd hM (Units.mk0 t ht) z
    simp only [Units.val_mul, Units.val_mk0] at hcont
    rw [hcont, hΦ, kpRankOneOuterIntegrand, dite_eq_right ht, hC]
    ring
  have hΦint : Integrable Φ μF := by
    have h2 := (hsumint.congr heq).const_mul C⁻¹
    refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hC0, one_mul]
  refine ⟨hΦint, ?_⟩
  rw [integral_congr_ae heq, integral_const_mul, hC] at hRcard
  have hRS : (R.card : ℂ) * X.scalarValue hn f 1 ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr hRne).ne') hf1
  have key : ((R.card : ℂ) * X.scalarValue hn f 1) * a = ((R.card : ℂ) * X.scalarValue hn f 1) *
      ((ε.val (g₁ * g₂).left : ℂ)⁻¹ * EQ * ∫ t, Φ t ∂μF) := by
    rw [show ((R.card : ℂ) * X.scalarValue hn f 1) * a = (R.card : ℂ) * (a * X.scalarValue hn f 1)
      by ring, hRcard]
    ring
  exact mul_left_cancel₀ hRS key

end Outer

end Langlands.KazhdanPatterson
