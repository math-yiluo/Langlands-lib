import Langlands.Global.AdelicEisensteinCompactBounds
import Langlands.Global.AdelicHeightPowerPolynomialBound
import Langlands.Global.AdelicParabolicProjectiveHeight
import Langlands.Global.ProjectiveHeightSummability

/-! # Polynomial bounds for parabolic cosets in a height band -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ENNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "C" => ParabolicRationalCosets F p
local notation "H" => adelicHeight F G rho
local notation "rep(" c ")" => ((Quotient.out c : rationalSubgroup F G) : A)

/-- For a character obtained from a projective embedding of the rational parabolic cosets,
a lower bound on the character height gives a summable majorant for the coset indicators
times a polynomial in the external adelic argument. -/
def ParabolicHeightBandCosetBoundStatement : Prop :=
  have := ‹IsAffine G.X.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  ∃ χ : rationalCharacters P, ∀ L : ℝ,
    ∃ (d : ℝ) (b : C → ℝ), 0 ≤ d ∧ Summable b ∧ (∀ c, 0 ≤ b c) ∧
      ∀ (g : A) (c : C), L ≤ hK.height (rep(c) * g) χ → 1 ≤ b c * H g ^ d

theorem IsIwasawaCompact.parabolicHeightBandCosetBound
    (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {n : ℕ} (σ : MatrixRepresentation G (Fin n)) (j : Fin n)
    (hstab : σ.HasExactCoordinateLineStabilizer (SubgroupFunctor.range p) j) :
    ParabolicHeightBandCosetBoundStatement hK rho := by
  obtain ⟨χ, D, hχ⟩ := exists_height_le_sub_log_parabolicProjectiveEmbedding σ j hK hstab
  let e := parabolicRationalProjectiveEmbedding σ j hstab
  obtain ⟨s, hs, hsum⟩ := summable_projectivization_mulHeight_rpow F (Fin n)
  let lam : ComplexCharacterParameter F P := (s : ℂ) ⊗ₜ[ℤ] χ
  have hnorm (x : A) : ‖hK.heightPower lam x‖ = Real.exp (s * hK.height x χ) := by
    rw [hK.norm_heightPower, parameterRealPart_tmul, Complex.ofReal_re, realParameterPairing_tmul]
  obtain ⟨A₀, d, hA₀, hd, hmul⟩ := hK.iwasawaHeightPowerPolynomialBound rho hN hrho lam
  let b₀ (c : C) := (e c).mulHeight ^ (-s)
  have hb₀ (c : C) : 0 ≤ b₀ c := Real.rpow_nonneg (e c).mulHeight_pos.le _
  have hdecay (c : C) : ‖hK.heightPower lam (rep(c))‖ ≤ Real.exp (s * D) * b₀ c := by
    obtain ⟨x, hx⟩ := (c.out : rationalSubgroup F G).property
    have he : Quotient.mk _ ⟨rational F G x, ⟨x, rfl⟩⟩ = c :=
      (congrArg (Quotient.mk _) (Subtype.ext hx)).trans c.out_eq
    have h := hχ x
    rw [he] at h
    rw [← hx, hnorm, show b₀ c = _ from Real.rpow_def_of_pos (e c).mulHeight_pos _,
      ← Projectivization.logHeight_eq_log_mulHeight, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change s * hK.height (rational F G x) χ ≤ s * D + (e c).logHeight * (-s)
    linarith only [mul_le_mul_of_nonneg_left h hs]
  refine ⟨χ, fun L => ?_⟩
  let B := Real.exp (-(s * L)) * A₀ * Real.exp (s * D)
  let b (c : C) := B * b₀ c
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Real.exp_pos _).le hA₀.le) (Real.exp_pos _).le
  refine ⟨d, b, hd, ((hsum s le_rfl).comp_injective e.injective).mul_left B,
    fun c => mul_nonneg hB (hb₀ c), fun g c hg => ?_⟩
  have hH : 0 ≤ H g ^ d :=
    Real.rpow_nonneg (zero_le_one.trans (one_le_adelicHeight F G rho hN g)) _
  have hlo : Real.exp (s * L) ≤ ‖hK.heightPower lam (rep(c) * g)‖ := by
    rw [hnorm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg hs)
  calc
    1 = Real.exp (-(s * L)) * Real.exp (s * L) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ Real.exp (-(s * L)) * (A₀ * H g ^ d * (Real.exp (s * D) * b₀ c)) :=
      mul_le_mul_of_nonneg_left (hlo.trans ((hmul (rep(c)) g).trans
        (mul_le_mul_of_nonneg_left (hdecay c) (mul_nonneg hA₀.le hH)))) (Real.exp_pos _).le
    _ = b c * H g ^ d := by dsimp [b, B]; ring

/-- The summable indicator bound gives a polynomial estimate for the counting sum
of all cosets in the character height band. -/
theorem ParabolicHeightBandCosetBoundStatement.exists_tsum_indicator_le
    (h : ParabolicHeightBandCosetBoundStatement hK rho) (hN : 0 < N) :
    ∃ χ : rationalCharacters P, ∀ L : ℝ,
      ∃ (d B : ℝ), 0 ≤ d ∧ 0 ≤ B ∧ ∀ g : A,
        (∑' c : C, if L ≤ hK.height (rep(c) * g) χ then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (B * H g ^ d) := by
  obtain ⟨χ, hχ⟩ := h
  refine ⟨χ, fun L => ?_⟩
  obtain ⟨d, b, hd, hb, hb₀, hb₁⟩ := hχ L
  refine ⟨d, ∑' c, b c, hd, tsum_nonneg hb₀, fun g => ?_⟩
  have hH : 0 ≤ H g ^ d :=
    Real.rpow_nonneg (zero_le_one.trans (one_le_adelicHeight F G rho hN g)) _
  rw [← hb.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun c => mul_nonneg (hb₀ c) hH)
    (hb.mul_right _)]
  exact ENNReal.tsum_le_tsum fun c => by
    split_ifs with hc
    · exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hb₁ g c hc)
    · exact bot_le

end Langlands.Global
