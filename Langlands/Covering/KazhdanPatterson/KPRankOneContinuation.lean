import Langlands.Covering.KazhdanPatterson.KPRankOneTateIntegrals
import Langlands.Covering.KazhdanPatterson.KPSimpleKernelExplicit

/-! # Laurent continuation of the averaged rank-one inner value -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit upperUnipotent)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits exponent torus)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord character character_apply
  character_unit)
open MeasureTheory
open Plancherel (finiteLaurentEvaluation)

attribute [local instance] trivialCoefficientAction

universe u

section Laurent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "𝒱" => ValuativeRel.valuation F

/-- The twisted root character agrees with the original one on units. -/
theorem kpUnramifiedRootCharacters_apply_unit (X : KPPrincipalSeriesCharacter σ D ε)
    (z : Fin (s + 1) → ℂˣ) (i j : Fin (s + 1)) {a : Fˣ} (ha : 𝒱 (a : F) = 1) :
    kpUnramifiedRootCharacters hϖ X H c hA hσ z i j a =
      kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i j a := by
  rw [kpUnramifiedRootCharacters, kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ,
    MonoidHom.mul_apply, character_unit hϖ _ ha, mul_one]

/-- The twisted root character at the uniformizer. -/
theorem kpUnramifiedRootCharacters_uniformizer' (X : KPPrincipalSeriesCharacter σ D ε)
    (z : Fin (s + 1) → ℂˣ) (i j : Fin (s + 1)) :
    kpUnramifiedRootCharacters hϖ X H c hA hσ z i j ϖ =
      kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i j ϖ * (z i ^ n / z j ^ n) := by
  rw [kpUnramifiedRootCharacters, kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ,
    MonoidHom.mul_apply, character_apply, Conductor.UnramifiedPrincipalSeries.ord_uniformizer,
    zpow_one]

/-- The inverse Tate factor of a twisted root character is a Laurent function of the
    parameters. -/
theorem isFiniteLaurentFunction_kpInverseTateFactor (X : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin s) :
    IsFiniteLaurentFunction (fun z =>
      kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ)) := by
  refine ⟨kpRegularizingPolynomial n ϖ (simpleSwap i) (fun a b =>
    kpRootPowerCharacter σ H c n hA hσ X.centralCharacter a b), fun z => ?_⟩
  rw [kpRegularizingPolynomial_eval hϖ, kpIntertwiningRegularizingFactor_simpleSwap]
  simp only [kpUnramifiedRootCharacters, kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Integer powers of one coordinate are Laurent functions. -/
theorem isFiniteLaurentFunction_coord_zpow {r : ℕ} (k : Fin r) (a : ℤ) :
    IsFiniteLaurentFunction (fun z : Fin r → ℂˣ => ((z k ^ a : ℂˣ) : ℂ)) := by
  convert IsFiniteLaurentFunction.monomial (r := r) (Pi.single k a) using 3 with z
  rw [Fintype.prod_eq_single k (fun l hl => by rw [Pi.single_eq_of_ne hl, zpow_zero]),
    Pi.single_eq_same]

/-- Integer powers of the twisted root value at the uniformizer are Laurent functions of the
    parameters. -/
theorem isFiniteLaurentFunction_kpUnramifiedRootCharacters_zpow
    (X : KPPrincipalSeriesCharacter σ D ε) (i j : Fin (s + 1)) (l : ℤ) :
    IsFiniteLaurentFunction (fun z =>
      ((kpUnramifiedRootCharacters hϖ X H c hA hσ z i j ϖ ^ l : ℂˣ) : ℂ)) := by
  have h := ((IsFiniteLaurentFunction.const
    (((kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i j ϖ) ^ l : ℂˣ) : ℂ)).mul
    (isFiniteLaurentFunction_coord_zpow i ((n : ℤ) * l))).mul
    (isFiniteLaurentFunction_coord_zpow j (-((n : ℤ) * l)))
  convert h using 2 with z
  rw [kpUnramifiedRootCharacters_uniformizer' hϖ H c hA hσ X z i j, mul_zpow, div_zpow,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, div_eq_mul_inv, ← zpow_neg]
  push_cast
  ring

end Laurent

section Substitution

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- The affine substitution `p = 1 + u t`. -/
theorem integral_comp_one_add_mul (t : F) (ht : t ≠ 0) (φ : F → ℂ) :
    ∫ u, φ (1 + u * t) ∂μF = ((absF t : ℝ) : ℂ)⁻¹ * ∫ p, φ p ∂μF := by
  have h1 := integral_comp_mul_left_residueAbs μF t ht (fun x => φ (1 + x))
  have h2 : ∫ x, φ (1 + x) ∂μF = ∫ p, φ p ∂μF := integral_add_left_eq_self φ 1
  simp only [mul_comm t] at h1
  rw [h1, h2]

/-- Integrability transfers along the affine substitution `p = 1 + u t`. -/
theorem integrable_of_integrable_comp_one_add_mul (t : F) (ht : t ≠ 0) {φ : F → ℂ}
    (h : Integrable (fun u => φ (1 + u * t)) μF) : Integrable φ μF := by
  have h1 := integrable_comp_mul_left_residueAbs μF t⁻¹ (inv_ne_zero ht) h
  have e : (fun x => φ (1 + t⁻¹ * x * t)) = fun x => φ (1 + x) := by
    funext x
    congr 2
    field_simp
  simp only [e] at h1
  have h2 := h1.comp_add_left (-1)
  simpa using h2

end Substitution

section Continuation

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

/-- The canonical map applied to the unramified sections of a fixed vector, at a fixed point, is a
    Laurent function of the parameters. -/
theorem isFiniteLaurentFunction_kpCanonicalScalarFamily (X : KPPrincipalSeriesCharacter σ D ε)
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)
    (f : letI := D.topology; (X.principalSeries hn).obj) (x : σ.Extension) :
    IsFiniteLaurentFunction (fun z => kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
        (X.unramifiedSectionEquiv hϖ hn z f)) x) := by
  obtain ⟨μ, R, hμ, hR⟩ := hex.exists hμF X hg
  have he : (fun z => kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
        (X.unramifiedSectionEquiv hϖ hn z f)) x) = (fun z =>
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).weylTwist hg).scalarValue
        hn (R z (X.unramifiedSectionEquiv hϖ hn z f)) x) := by
    funext z
    rw [kpCanonicalScalarFamily_scalarValue hex X hg hμ hR]
  rw [he]
  exact hR.isKPLaurentIntertwinerFamily hϖ hn X H c hA hσ f x

include hσ hμF hex in
/-- The averaged inner integrand is integrable in the convergence chamber. -/
theorem integrable_kpPowerClassWeight_averaged (hskew : ∀ a b, H b a = (H a b)⁻¹)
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
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ X H c hA hσ (simpleSwap i)) (t : Fˣ) :
    letI : MeasurableSpace F := borel F
    Integrable (fun u => kpPowerClassWeight n (kpRootPowerCharacter σ H c n hA hσ
        (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
        i.castSucc i.succ) (1 + u * t) *
      (if 𝒱 (u / (1 + u * t)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0)) μF := by
  let _ : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have : BorelSpace F := ⟨rfl⟩
  have hA' := fun d => kpCanonicalScalarFamily_dilate_eq_integral hμF hex X i h₁ h₂ z hz
    (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d))) t d
  have hsum := integrable_finsetSum R (fun d _ => (hA' d).1)
  have hnull : μF {-((t : F)⁻¹)} = 0 := measure_singleton_eq_zero hϖ μF _
  have hae : ∀ᵐ u ∂μF, u ≠ -((t : F)⁻¹) := by
    rw [ae_iff]
    simpa using hnull
  set C : ℂ := (R.card : ℂ) * X.scalarValue hn f 1 with hC
  have hC0 : C ≠ 0 := mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr hRne).ne') hf1
  have heq : (fun u => ∑ d ∈ R, (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X
      z).scalarValue hn (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d)))
      (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (((d⁻¹ : Fˣ) : F) * u) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F))) =ᵐ[μF]
      (fun u => C * (kpPowerClassWeight n (kpRootPowerCharacter σ H c n hA hσ
        (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
        i.castSucc i.succ) (1 + u * t) *
      (if 𝒱 (u / (1 + u * t)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0))) := by
    filter_upwards [hae] with u hu
    have hut : 1 + u * (t : F) ≠ 0 := by
      intro h
      apply hu
      have ht : (t : F) ≠ 0 := t.ne_zero
      field_simp
      linear_combination h
    rw [sum_dilate_integrand_eq hskew hrad X i f fN N₀ hfN R hR M Nd hNd hM z t u hut, hC]
  have h2 := (hsum.congr heq).const_mul C⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [← mul_assoc, inv_mul_cancel₀ hC0, one_mul]

include hσ in
/-- The averaged inner value in the convergence chamber. For `z` in the chamber, the sum over
    representatives `d` of `|d|` times the canonical map of `g₂` at `g₁⁻¹ ũ(d t)` on the test
    vectors is `ε(g₁g₂)⁻¹ |R| S_f(1) |t|⁻¹` times the explicit inner value. -/
theorem sum_kpCanonicalScalarFamily_dilate_eq_innerValue_of_mem (hskew : ∀ a b, H b a = (H a b)⁻¹)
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
    (t : Fˣ) (z : Fin (s + 1) → ℂˣ)
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ X H c hA hσ (simpleSwap i)) :
    letI : MeasurableSpace F := borel F
    ∑ d ∈ R, (absF (d : F) : ℂ) * kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
          (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d))))
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F)) =
      (ε.val (g₁ * g₂).left : ℂ)⁻¹ * ((R.card : ℂ) * X.scalarValue hn f 1) *
        ((absF (t : F) : ℝ) : ℂ)⁻¹ *
        kpRankOneInnerValue ϖ n μF
          (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i.castSucc i.succ)
          (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
          (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M (ord hϖ t) := by
  classical
  let _ : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have : BorelSpace F := ⟨rfl⟩
  let χ := kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i.castSucc i.succ
  -- the computation in the convergence chamber
  have hημ : ∀ ζ : Fˣ, ζ ^ n = 1 → kpRootPowerCharacter σ H c n hA hσ
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
      i.castSucc i.succ ζ = 1 := fun ζ hζ =>
    kpRootPowerCharacter_apply_of_pow_eq_one σ H c n hA hσ _ _ _ hζ
  have hηχ : ∀ a : Fˣ, 𝒱 (a : F) = 1 → kpRootPowerCharacter σ H c n hA hσ
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
      i.castSucc i.succ a = χ a := fun a ha =>
    kpUnramifiedRootCharacters_apply_unit hϖ H c hA hσ X z _ _ ha
  have hmem : (i.castSucc, i.succ) ∈
      GeneralLinear.permutationInversions (s + 1) (simpleSwap i) := by
    rw [permutationInversions_simpleSwap]
    exact Finset.mem_singleton_self _
  have hlt : ‖(kpRootPowerCharacter σ H c n hA hσ
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
      i.castSucc i.succ ϖ : ℂ)‖ < 1 := by
    have hz' := hz
    simp only [kpUnramifiedConvergenceChamber, Set.mem_ofPred_eq] at hz'
    exact hz' (i.castSucc, i.succ) hmem
  have ht : (t : F) ≠ 0 := t.ne_zero
  set φ : F → ℂ := fun p => kpPowerClassWeight n (kpRootPowerCharacter σ H c n hA hσ
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
      i.castSucc i.succ) p *
    (if 𝒱 ((p - 1) / ((t : F) * p)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0) with hφ
  have hpt : (fun u => kpPowerClassWeight n (kpRootPowerCharacter σ H c n hA hσ
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
      i.castSucc i.succ) (1 + u * t) *
      (if 𝒱 (u / (1 + u * t)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0)) = fun u => φ (1 + u * t) := by
    funext u
    have key : ((1 + u * (t : F)) - 1) / ((t : F) * (1 + u * t)) = u / (1 + u * t) := by
      rw [add_sub_cancel_left, mul_comm u, mul_div_mul_left _ _ ht]
    simp only [hφ, key]
  have hintu := integrable_kpPowerClassWeight_averaged hμF hex hskew hrad X i h₁ h₂ f fN N₀ hfN
    hf1 R hR hRne M Nd hNd hM z hz t
  have hintp : Integrable φ μF := by
    refine integrable_of_integrable_comp_one_add_mul μF (t : F) ht ?_
    rw [← hpt]
    exact hintu
  have hval : kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ) *
      ∫ p, φ p ∂μF = kpRankOneInnerValue ϖ n μF χ
        (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
        (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M (ord hϖ t) :=
    kpInverseTateFactor_mul_integral_eq_innerValue hϖ μF hn _ χ hημ hηχ hlt t M hintp
  rw [sum_kpCanonicalScalarFamily_dilate hμF hex hskew hrad X i h₁ h₂ f fN N₀ hfN R hR M Nd hNd hM z
    hz t, hpt, integral_comp_one_add_mul μF (t : F) ht φ, ← hval]
  ring

include hσ in
/-- **Continuation of the averaged inner value.** For all parameters `z`, the sum over
    representatives `d` of `|d|` times the canonical map of `g₂` at `g₁⁻¹ ũ(d t)` on the test
    vectors is `ε(g₁g₂)⁻¹ |R| S_f(1) |t|⁻¹` times the explicit inner value. -/
theorem sum_kpCanonicalScalarFamily_dilate_eq_innerValue (hskew : ∀ a b, H b a = (H a b)⁻¹)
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
    (t : Fˣ) (z : Fin (s + 1) → ℂˣ) :
    letI : MeasurableSpace F := borel F
    ∑ d ∈ R, (absF (d : F) : ℂ) * kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
          (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d))))
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F)) =
      (ε.val (g₁ * g₂).left : ℂ)⁻¹ * ((R.card : ℂ) * X.scalarValue hn f 1) *
        ((absF (t : F) : ℝ) : ℂ)⁻¹ *
        kpRankOneInnerValue ϖ n μF
          (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i.castSucc i.succ)
          (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
          (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M (ord hϖ t) := by
  classical
  let _ : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have : BorelSpace F := ⟨rfl⟩
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  let χ := kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i.castSucc i.succ
  have hL : IsFiniteLaurentFunction (fun z => ∑ d ∈ R, (absF (d : F) : ℂ) *
      kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
          (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d))))
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F))) :=
    IsFiniteLaurentFunction.sum R (fun d _ => (IsFiniteLaurentFunction.const _).mul
      (isFiniteLaurentFunction_kpCanonicalScalarFamily hμF hex X h₂ (fN (Nd d)) _))
  have hR' : IsFiniteLaurentFunction (fun z =>
      (ε.val (g₁ * g₂).left : ℂ)⁻¹ * ((R.card : ℂ) * X.scalarValue hn f 1) *
        ((absF (t : F) : ℝ) : ℂ)⁻¹ *
        kpRankOneInnerValue ϖ n μF χ
          (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
          (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M (ord hϖ t)) := by
    apply (IsFiniteLaurentFunction.const _).mul
    by_cases h1 : 1 ≤ (M : ℤ) + ord hϖ t
    · have e : (fun z => kpRankOneInnerValue ϖ n μF χ
          (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
          (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M (ord hϖ t)) =
          fun z => kpInverseTateFactor ϖ
            (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ) *
            ∫ p, (kpPowerUnitSet ϖ n ((M : ℤ) + ord hϖ t).toNat).indicator
              (kpPowerClassWeight n χ) p ∂μF := by
        funext z
        unfold kpRankOneInnerValue
        rw [ite_eq_left h1]
      rw [e]
      exact (isFiniteLaurentFunction_kpInverseTateFactor hϖ H c hA hσ X i).mul
        (IsFiniteLaurentFunction.const _)
    · by_cases h2 : ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ a = 1
      · have e : (fun z => kpRankOneInnerValue ϖ n μF χ
            (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
            (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M (ord hϖ t)) =
            fun z => ((kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ ^
              (-((-((M : ℤ) + ord hϖ t)) / (n : ℤ))) : ℂˣ) : ℂ) *
              (μF.real (unitPowerSet F n) : ℂ) := by
          funext z
          unfold kpRankOneInnerValue
          rw [ite_eq_right h1, ite_eq_left h2]
        rw [e]
        exact (isFiniteLaurentFunction_kpUnramifiedRootCharacters_zpow hϖ H c hA hσ X _ _ _).mul
          (IsFiniteLaurentFunction.const _)
      · have e : (fun z => kpRankOneInnerValue ϖ n μF χ
            (kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ))
            (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ ϖ) M (ord hϖ t)) =
            fun _ => (0 : ℂ) := by
          funext z
          unfold kpRankOneInnerValue
          rw [ite_eq_right h1, ite_eq_right h2]
        rw [e]
        exact IsFiniteLaurentFunction.const 0
  have key := IsFiniteLaurentFunction.eq_of_eqOn_open hL hR'
    (isOpen_kpUnramifiedConvergenceChamber hϖ X H c hA hσ (simpleSwap i))
    (kpUnramifiedConvergenceChamber_nonempty hϖ X H c hA hσ (simpleSwap i) hn0)
    (fun z' hz' => sum_kpCanonicalScalarFamily_dilate_eq_innerValue_of_mem hμF hex hskew hrad X i h₁ h₂
      f fN N₀ hfN hf1 R hR hRne M Nd hNd hM t z' hz')
  exact congrFun key z

end Continuation

end Langlands.KazhdanPatterson
