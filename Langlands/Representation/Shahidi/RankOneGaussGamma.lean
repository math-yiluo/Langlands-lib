import Langlands.Representation.Shahidi.RankOneJacquetGauss
import Langlands.Representation.GodementJacquet.TateScalarFunctionalEquation
import Langlands.Representation.GodementJacquet.TateRationalGaussFunctionalEquation
import Langlands.HarmonicAnalysis.PadicLatticeHaarProof

/-! # The JPSS equation on the scalar Tate test space -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet GodementJacquet.Padic HarmonicAnalysis
  LocalFactor.PadicAbelian MeasureTheory RankinSelberg Whittaker

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local notation "q" => F.canonicalTopologicalData.residueCardinality
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldNonarchimedean : NonarchimedeanRing F.Carrier := by
  convert! ValuativeRel.nonarchimedeanRing F.Carrier
  exact Valuation.toTopologicalSpace_eq _
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance unitMeasurable : MeasurableSpace F.Carrierˣ := borel _
private local instance unitBorel : BorelSpace F.Carrierˣ := ⟨rfl⟩
private local instance glMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear (n + 1) F.Carrier) := borel _
private local instance glBorel (n : ℕ) : BorelSpace (GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (n : ℕ) : MeasurableSpace (upperUnipotent (n + 1) F.Carrier) := borel _
private local instance unipotentBorel (n : ℕ) : BorelSpace (upperUnipotent (n + 1) F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable : MeasurableSpace (LeftUnipotentQuotient 0 F.Carrier) := borel _
private local instance quotientBorel : BorelSpace (LeftUnipotentQuotient 0 F.Carrier) := ⟨rfl⟩

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (χ : Quasicharacter F.Carrier)
  (ν : AdditiveHaarMeasure F.Carrier)

local notation "πχ" => rankOneCharacter (χ : F.Carrierˣ →* ℂˣ)
local notation "π₁" => rankOneCharacter (1 : F.Carrierˣ →* ℂˣ)
local notation "ℓχ" => tateCharacterFunctional F.Carrier ψ (χ : F.Carrierˣ →* ℂˣ)
local notation "ℓ₁" => rankOneTrivialInverseFunctional ψ

/-- In the scalar Tate convention, the JPSS rank-one gamma equation relates
the rational Mellin continuations of a test and its plus Fourier transform. -/
def IsRankOneScalarGammaEquation (G : RatFunc ℂ) : Prop :=
  ∀ Φ : SchwartzBruhat F.Carrier, ∃ Φhat : SchwartzBruhat F.Carrier,
    (∀ y, Φhat y = fourierIntegral ψ ν Φ y) ∧
    ∃ R Rd : RatFunc ℂ,
      HasRationalContinuation q
        (scalarMellinIntegral (T).normalizedAbs (localMultiplicativeHaar F.Carrier)
          (fun a => (χ a : ℂ)) 1 Φ) R ∧
      HasRationalContinuation q
        (scalarMellinIntegral (T).normalizedAbs (localMultiplicativeHaar F.Carrier)
          (fun a => (χ⁻¹ a : ℂ)) 1 Φhat) Rd ∧
      GammaFunctionalEquation q 1 0 G R Rd

set_option maxHeartbeats 2300000 in
/-- The unit vectors in the rank-one JPSS relation supply the scalar
functional equation on all Tate tests. -/
theorem isRankOneScalarGammaEquation_of_factor {G : RatFunc ℂ}
    (hG : IsPadicSymmetricGammaFactor F ψ ν πχ π₁ G) :
    IsRankOneScalarGammaEquation F ψ χ ν G := by
  have hg : IsEqualRankGammaFactor q ψ (normalizedAbsoluteValue T) ν πχ π₁ G := by
    apply isPairGammaFactor_self.mp
    exact (isPadicSymmetricGammaFactor_of_le (n := 0) (r := 0) (Nat.le_refl 0)).mp hG
  let := unipotentHaar_isMulRightInvariant F.Carrier 0
  obtain ⟨ζ, _, _, hEq⟩ := hg.2.2.2 (rankOneQuotientHaar F.Carrier)
    (rankOneQuotientHaar_isCompatible F.Carrier) ℓχ ℓ₁
    (tateCharacterFunctional_ne_zero F.Carrier ψ (χ : F.Carrierˣ →* ℂˣ))
    (rankOneTrivialInverseFunctional_ne_zero ψ)
  intro Φ
  obtain ⟨Ψ, R, Rd, hψ, hR, hRd, hFE⟩ :=
    hEq (modelMap πχ ℓχ 1) (modelMap π₁ ℓ₁ 1) (tateRowTest F.Carrier Φ)
  rw [tateEqualRankIntegral_unit_eq_scalar, tateScalarRowTest_tateRowTest] at hR
  rw [tateDualEqualRankIntegral_unit_eq_scalar] at hRd
  refine ⟨tateScalarRowTest F.Carrier Ψ,
    fun y => (tateScalarFourierPair_of_row ψ ν Φ Ψ hψ y).2, R, Rd, hR, ?_, ?_⟩
  · simpa only [quasicharacter_inv_coe] using hRd
  · simpa only [GammaFunctionalEquation, pow_zero] using hFE

private theorem cosetTest_one_neg (m : ℤ) (x : F.Carrier) :
    cosetTest T m 1 (-x) = cosetTest T m (-1) x := by
  simp only [cosetTest_coe]
  have he : -x ∈ {z : F.Carrier | z - 1 ∈ (T).additiveLattice m} ↔
      x ∈ {z : F.Carrier | z - (-1) ∈ (T).additiveLattice m} := by
    change -x - 1 ∈ (T).additiveLattice m ↔ x - (-1) ∈ (T).additiveLattice m
    rw [show -x - 1 = -(x - (-1)) by ring]
    exact ((T).additiveLattice m).neg_mem_iff
  by_cases hx : x ∈ {z : F.Carrier | z - (-1) ∈ (T).additiveLattice m}
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (he.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hm => hx (he.mp hm))]

set_option maxHeartbeats 1100000 in
private theorem zeta_cosetTest_negOne (m : ℤ) (hm : m < 0)
    (ha : ((T).multiplicativeConductor χ⁻¹ : ℤ) ≤ -m) (s : ℂ) :
    zeta T ν.measure (cosetTest T m (-1)) χ⁻¹ s =
      (χ⁻¹ (-1) : ℂ) * ((ν.measure ((T).additiveLattice m : Set F.Carrier)).toReal : ℂ) := by
  let b : F.Carrierˣ := -1
  have hb : (b : F.Carrier) = -1 := rfl
  have ho : (T).ord (b : F.Carrier) = 0 := by
    rw [hb]
    simpa only [PadicField.TopologicalData.ord, Valuation.map_neg] using (T).ord_one
  have hbL : (b : F.Carrier) ∉ (T).additiveLattice m := by
    intro hb'
    have h := (gauss_valuation_le_exp_iff T b.ne_zero m).mp hb'
    omega
  have hχ := (conductorAt_iff T χ⁻¹ _).mpr rfl
  have h := zeta_coset_of_not_mem T χ⁻¹ hχ ν s m b hbL
  rw [ite_eq_left (by omega), (T).ord_eq_zero_iff_normalizedAbs b |>.mp ho] at h
  simpa only [b, hb, cosetTest_coe, Real.log_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one] using h

set_option maxHeartbeats 2300000 in
/-- On the right convergence ray, Fourier transformation of a sufficiently
small coset at one relates the lattice Gauss integral to the reciprocal gamma
factor. The Fourier square at the coset at minus one gives the character sign. -/
theorem rankOneJacquetGauss_gamma_coset (hν : IsSelfDual ψ ν) {G : RatFunc ℂ}
    (hG : IsRankOneScalarGammaEquation F ψ χ ν G)
    (m : ℤ) (hm : m < 0) (ha : ((T).multiplicativeConductor χ⁻¹ : ℤ) ≤ -m) :
    ∃ b : ℝ, ∀ t : ℝ, b < t →
      G.denom.eval (spectralPoint q t) ≠ 0 →
      RatFunc.eval (RingHom.id ℂ) (spectralPoint q t) G *
        rankOneJacquetGauss F ν ψ χ t ((T).additiveConductor ψ - m) = (χ⁻¹ (-1) : ℂ) := by
  let η := cosetTest T m 1
  obtain ⟨Φ, hΦ, -⟩ := tateRationalGaussFunctionalEquationStatement F ν ψ χ⁻¹ η
  obtain ⟨Φhat, hΦhat, R, Rd, hR, hRd, hFE⟩ := hG Φ
  have hhat : Φhat = cosetTest T m (-1) := by
    apply Subtype.ext
    funext y
    rw [hΦhat]
    have hfun : (Φ : F.Carrier → ℂ) = fourierTransform ψ ν η :=
      funext fun x => (hΦ x).2
    rw [hfun, (hν η).2, cosetTest_one_neg]
  subst Φhat
  let c : ℂ := ((ν.measure ((T).additiveLattice m : Set F.Carrier)).toReal : ℂ)
  let u : ℂ := ((ν.measure (integralUnits T)).toReal : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr ((padicLatticeHaar F T).1 ν m).2.1.ne'
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (tate_integralUnits_mass_pos F ν).ne'
  let k := u⁻¹ * c
  have hk : k ≠ 0 := mul_ne_zero (inv_ne_zero hu) hc
  have hd (s : ℂ) : scalarMellinIntegral (T).normalizedAbs
      (localMultiplicativeHaar F.Carrier) (fun a => (χ⁻¹ a : ℂ)) 1 (cosetTest T m (-1)) s =
        k * (χ⁻¹ (-1) : ℂ) := by
    rw [scalarMellinIntegral_eq_zeta F ν χ⁻¹, zeta_cosetTest_negOne F χ ν m hm ha]
    dsimp only [k, c, u]
    ring
  have hdC : HasRationalContinuation q
      (scalarMellinIntegral (T).normalizedAbs (localMultiplicativeHaar F.Carrier)
        (fun a => (χ⁻¹ a : ℂ)) 1 (cosetTest T m (-1))) (RatFunc.C (k * (χ⁻¹ (-1) : ℂ))) := by
    refine ⟨0, fun s _ => ⟨?_, ?_⟩⟩
    · rw [RatFunc.denom_C, Polynomial.eval_one]
      exact one_ne_zero
    · rw [hd, RatFunc.eval_C, RingHom.id_apply]
  obtain rfl := hRd.unique (T).residueCardinality_gt_one hdC
  have htest (y : F.Carrier) : Φ y = c * ψ.complex (1 * y) *
      ((T).additiveLattice ((T).additiveConductor ψ - m) : Set F.Carrier).indicator
        (fun _ => (1 : ℂ)) y := by
    rw [(hΦ y).2]
    change fourierIntegral ψ ν (cosetTest T m 1) y = _
    rw [cosetTest_coe]
    exact (padicLatticeFourier F T ψ ν m 1 y).2
  have ho (s : ℂ) : scalarMellinIntegral (T).normalizedAbs
      (localMultiplicativeHaar F.Carrier) (fun a => (χ a : ℂ)) 1 Φ s =
      k * rankOneJacquetGauss F ν ψ χ s ((T).additiveConductor ψ - m) := by
    have he := zeta_fourierCoset_unit T ν ψ χ⁻¹ (1 - s) c ((T).additiveConductor ψ - m)
      (1 : F.Carrierˣ)
    have hi : (χ⁻¹)⁻¹ = χ := ContinuousMonoidHom.ext fun a => inv_inv (χ a)
    rw [hi] at he
    simp only [sub_sub_cancel, Units.val_one, map_one, (T).normalizedAbs_one, Real.log_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, (T).ord_one, sub_zero, one_mul] at he
    rw [scalarMellinIntegral_eq_zeta F ν χ, funext htest]
    simp only [one_mul] at ⊢
    rw [he, ← mul_assoc]
    rfl
  obtain ⟨b, hb⟩ := hR
  refine ⟨b, fun t ht hGt => ?_⟩
  have ht' : b < ((t : ℂ)).re := by simpa only [Complex.ofReal_re] using ht
  obtain ⟨hregular, hvalue⟩ := hb t ht'
  rw [ho] at hvalue
  have h := hFE (t : ℂ) hregular (by
    rw [RatFunc.denom_C, Polynomial.eval_one]
    exact one_ne_zero) hGt
  simp only [pow_zero, one_mul, RatFunc.eval_C, RingHom.id_apply, ← hvalue] at h
  apply mul_left_cancel₀ hk
  rw [mul_left_comm, ← h]

private theorem tateConvergesAt_on_right :
    ∃ b : ℝ, ∀ s : ℂ, b < s.re → ConvergesAt T (uniformizerUnit T) χ s := by
  have hq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (T).residueCardinality_gt_one)
  let r : ℝ := ‖(χ (uniformizerUnit T) : ℂ)‖
  have hr : 0 < r := norm_pos_iff.mpr (χ (uniformizerUnit T)).ne_zero
  refine ⟨Real.log r / Real.log (q : ℝ), fun s hs => ?_⟩
  have hb := (div_lt_iff₀ hq).mp hs
  change r * Real.exp (-s.re * Real.log (q : ℝ)) < 1
  rw [← Real.exp_log hr, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
  linarith

set_option maxHeartbeats 1300000 in
private theorem rankOneJacquetGauss_stable (s : ℂ)
    (hs : ConvergesAt T (uniformizerUnit T) χ s)
    (j j' : ℕ) (hj : max ((T).multiplicativeConductor χ⁻¹) 1 ≤ j)
    (hj' : max ((T).multiplicativeConductor χ⁻¹) 1 ≤ j') :
    rankOneJacquetGauss F ν ψ χ s ((T).additiveConductor ψ + j) =
      rankOneJacquetGauss F ν ψ χ s ((T).additiveConductor ψ + j') := by
  let a := (T).multiplicativeConductor χ⁻¹
  let n := (T).additiveConductor ψ
  let ϖ := uniformizerUnit T
  have hϖ : (T).ord (ϖ : F.Carrier) = 1 := uniformizerUnit_ord T
  have hχ : ConductorAt T χ⁻¹ a := (conductorAt_iff T χ⁻¹ a).mpr rfl
  have hψ : AdditiveConductorAt T ψ.toAddChar n := (T).additiveConductor_spec ψ
  have hsinv : ConvergesAt T ϖ (χ⁻¹)⁻¹ (1 - (1 - s)) := by
    rw [show (χ⁻¹)⁻¹ = χ from ContinuousMonoidHom.ext fun x => inv_inv (χ x),
      sub_sub_cancel]
    exact hs
  unfold rankOneJacquetGauss
  by_cases ha : a = 0
  · have hga := setIntegral_additiveLattice_gauss_unramified T ϖ hϖ χ⁻¹
      (ha ▸ hχ) ψ hψ ν hsinv
    rw [hga j ((le_max_right _ _).trans hj), hga j' ((le_max_right _ _).trans hj')]
  · have hga := setIntegral_additiveLattice_gauss_ramified T ϖ hϖ χ⁻¹ hχ ha ψ hψ ν hsinv
    rw [hga j, hga j', ite_eq_left ((le_max_left _ _).trans hj),
      ite_eq_left ((le_max_left _ _).trans hj')]

set_option maxHeartbeats 1300000 in
/-- The Gauss identity holds for all sufficiently large lattice truncations
on one right real ray, where the original scalar Mellin tests converge. -/
theorem rankOneJacquetGauss_gamma_on_right (hν : IsSelfDual ψ ν) {G : RatFunc ℂ}
    (hG : IsRankOneScalarGammaEquation F ψ χ ν G) :
    ∃ (b : ℝ) (d₀ : ℤ), ∀ (t : ℝ), b < t →
      ConvergesAt T (uniformizerUnit T) χ t ∧
      ∀ d : ℤ, d₀ ≤ d → G.denom.eval (spectralPoint q t) ≠ 0 →
        RatFunc.eval (RingHom.id ℂ) (spectralPoint q t) G *
          rankOneJacquetGauss F ν ψ χ t d = (χ⁻¹ (-1) : ℂ) := by
  let n := (T).additiveConductor ψ
  let a := (T).multiplicativeConductor χ⁻¹
  let j₀ := max a 1
  let m : ℤ := -(j₀ : ℤ)
  have h₀ : 1 ≤ j₀ := le_max_right _ _
  have ha : a ≤ j₀ := le_max_left _ _
  have hm : m < 0 := by dsimp only [m]; omega
  have hma : (a : ℤ) ≤ -m := by dsimp only [m]; omega
  obtain ⟨b, hb⟩ := rankOneJacquetGauss_gamma_coset F ψ χ ν hν hG m hm hma
  obtain ⟨c, hc⟩ := tateConvergesAt_on_right F χ
  refine ⟨max b c, n + j₀, fun t ht => ?_⟩
  have hs : ConvergesAt T (uniformizerUnit T) χ t := hc t (by
    rw [Complex.ofReal_re]
    exact (le_max_right _ _).trans_lt ht)
  refine ⟨hs, fun d hd hGd => ?_⟩
  let j := (d - n).toNat
  have hj : (j : ℤ) = d - n := Int.toNat_of_nonneg (by omega)
  have hj₀ : j₀ ≤ j := by omega
  have hval := hb t ((le_max_left _ _).trans_lt ht) hGd
  change _ * rankOneJacquetGauss F ν ψ χ t (n - m) = _ at hval
  rw [show n - m = n + (j₀ : ℤ) by dsimp only [m]; omega] at hval
  rw [show d = n + (j : ℤ) by omega,
    rankOneJacquetGauss_stable F ψ χ ν t hs j j₀ hj₀ le_rfl]
  exact hval

end Langlands.Shahidi
