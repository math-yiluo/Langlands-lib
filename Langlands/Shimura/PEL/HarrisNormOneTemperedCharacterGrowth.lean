import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeGroupProof
import Langlands.Shimura.PEL.HarrisNormalRepresentativeCharacterGrowth
import Langlands.Shimura.PEL.HarrisNormOneRankTwoTranslatedCartanBound
import Langlands.Shimura.PEL.HarrisNormOneUnitaryCartanCover

/-! # Logarithmic height growth of the weighted tempered character -/

noncomputable section

open Algebra Matrix MeasureTheory NumberField
open Langlands.Analysis Langlands.RealReductive.Bridge
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "I" => E →+* ℝ
local notation "H" => harrisNormOneSquaredHeight D C
local notation "L(" g ")" => (1 + Real.log (H g))
local notation "W(" Θ ", " g ")" =>
  Real.sqrt (harrisAbsoluteWeylDiscriminant D C (Subtype.val g)) * ‖Θ (Subtype.val g)‖

private theorem one_le_logHeight (g : G₁) : 1 ≤ L(g) :=
  le_add_of_nonneg_right (Real.log_nonneg (one_le_harrisNormOneSquaredHeight D C g))

private theorem split_pow_le_log_mul {t a x : ℝ} (ht : 0 ≤ t) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hExp : Real.exp (2 * t) ≤ a * x) (N : ℕ) :
    (1 + t) ^ N ≤ (1 + Real.log a) ^ N * (1 + Real.log x) ^ N := by
  have ha' := zero_lt_one.trans_le ha
  have hx' := zero_lt_one.trans_le hx
  have hlog := (Real.log_le_log_iff (Real.exp_pos _) (mul_pos ha' hx')).2 hExp
  rw [Real.log_exp, Real.log_mul ha'.ne' hx'.ne'] at hlog
  have hprod := mul_nonneg (Real.log_nonneg ha) (Real.log_nonneg hx)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith only [ht])
    (by nlinarith only [ht, hlog, hprod]) N

private theorem regularWeight_conj (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁)
    (hμ : μ.IsHaarMeasure) (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ)
    (hχ : HasCentralCharacter σ P.linearAction χ⁻¹) (hΘ : P.IsRegularCharacterFunction μ χ Θ)
    {g y : G₁} (hg : IsRegularSemisimple D C g.val) (hgy : IsConj g.val y.val) :
    IsRegularSemisimple D C y.val ∧ W(Θ, g) = W(Θ, y) := by
  have hs := isStablyConjugate_of_isConj D hgy
  refine ⟨IsRegularSemisimple.of_isStablyConjugate D C hg hs, ?_⟩
  rw [harrisAbsoluteWeylDiscriminant_eq_of_isStablyConjugate D C hs,
    harrisRegularCharacterInvariance D C χ μ hμ P Θ hχ hΘ hg hgy]

section SplitHeight

variable {r : ℕ} (D' : CentralSimpleUnitaryData E F A (r + 2))
  (C' : HarrisSignatureCharts D'.toSecondKindInvolution (r + 2) Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)
  {m : ℕ} (eSplit : Fin (m + 1) ≃ J × Fin (r + 2))

local notation "d'" => C'.distinguished
local notation "s'" => harrisNormOneWittCoordinates r d'
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "X'" => harrisNormOneSplitGenerator D' C' re eSplit

private theorem split_pow_le_logHeight (he : eSplit 0 = (re d', 0))
    (g b : normOne D'.rationalInvolution) (t : ℝ) (ht : 0 ≤ t) (x : Fin m → ℝ)
    (z : I → Fin (r + 2) → ℂ)
    (hb : normOneConjugatedMatrixRealization D' C' s' b = fun v => Matrix.diagonal (z v))
    (hz : ‖z d' 0‖ = 1)
    (hgy : IsConj g.val (b * harrisNormOneMatrixExponential D' C' (X' (Fin.cons t x))).val)
    (N : ℕ) :
    (1 + t) ^ N ≤ (1 + Real.log (r + 2 : ℕ)) ^ N *
      (1 + Real.log (harrisNormOneSquaredHeight D' C' g)) ^ N := by
  let y := b * harrisNormOneMatrixExponential D' C' (X' (Fin.cons t x))
  let phase := harrisNormOneSplitAngles D' C' re eSplit x
  let eigenvalues (v : I) (i : Fin (r + 2)) :=
    (Real.exp (rankOneVandermondeWeights r d' v i * t) : ℂ) *
      (z v i * Complex.exp ((phase v i : ℂ) * Complex.I))
  let S : Matˣ := (harrisWittMatrixUnit r)⁻¹
  let Xg : Matˣ := pointMatrixUnitAt D' C' g.val d'
  let Xy : Matˣ := pointMatrixUnitAt D' C' y.val d'
  let Y : Matˣ := S * Xy * S⁻¹
  have hY : (Y : Mat) = Matrix.diagonal (eigenvalues d') := by
    have hdiag := congrFun (harrisNormOneSplitPoint_diagonal D' C' re eSplit he b z hb t x) d'
    rw [normOneConjugatedMatrixRealization_apply] at hdiag
    let U : Matˣ := if d' = d' then S else 1
    change (↑U : Mat) * pointMatrices D' C' y.val d' * (↑U⁻¹ : Mat) =
      Matrix.diagonal (eigenvalues d') at hdiag
    simpa only [Y, Xy, Units.val_mul, pointMatrixUnitAt_val, U, ite_eq_left rfl] using hdiag
  have hnormal : IsStarNormal (Y : Mat) := by
    rw [hY, isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  have hmat : IsConj Xg Xy :=
    isConj_pointMatrixUnitAt_of_isStablyConjugate D' C' (isStablyConjugate_of_isConj D' hgy) d'
  have hconjY : IsConj Xy Y := isConj_iff.mpr ⟨S, rfl⟩
  have hconj : IsConj Xg Y := hmat.trans hconjY
  have hheight : (∑ i, ∑ j, ‖(Y : Mat) i j‖ ^ 2) ≤
      ((r + 2 : ℕ) : ℝ) * harrisNormOneSquaredHeight D' C' g := by
    have h := harrisCartanHeightBound (r + 2) Xg Y hconj hnormal
    simpa only [Xg, pointMatrixUnitAt_val, harrisNormOneSquaredHeight] using h
  have hexp : ‖(Y : Mat) 0 0‖ = Real.exp t := by
    rw [hY, Matrix.diagonal_apply_eq]
    simp [eigenvalues, rankOneVandermondeWeights, hz, Complex.norm_exp_ofReal_mul_I]
  have hentry : ‖(Y : Mat) 0 0‖ ^ 2 ≤ ∑ i, ∑ j, ‖(Y : Mat) i j‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j => ‖(Y : Mat) 0 j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ 0)).trans <|
      Finset.single_le_sum (f := fun i => ∑ j, ‖(Y : Mat) i j‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ 0)
  have hExp : Real.exp (2 * t) ≤ ((r + 2 : ℕ) : ℝ) * harrisNormOneSquaredHeight D' C' g := by
    rw [two_mul, Real.exp_add, ← pow_two, ← hexp]
    exact hentry.trans hheight
  exact split_pow_le_log_mul ht (by exact_mod_cast (show 1 ≤ r + 2 by omega))
    (one_le_harrisNormOneSquaredHeight D' C' g) hExp N

end SplitHeight

/-- The discriminant-weighted tempered character on the regular norm-one locus
is bounded by a constant times a nonnegative integral power of `1 + log H`. -/
def HarrisNormOneRegularTemperedCharacterGrowthStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∃ (B : ℝ) (N : ℕ), 0 < B ∧ ∀ g : G₁, IsRegularSemisimple D C g.val →
      W(Θ, g) ≤ B * L(g) ^ N

theorem harrisNormOneRegularTemperedCharacterGrowth :
    HarrisNormOneRegularTemperedCharacterGrowthStatement.{u,v,w,h} D C := by
  obtain ⟨r, hr⟩ : ∃ r, n = r + 2 := ⟨n - 2, by have := D.rank_gt_one; omega⟩
  subst n
  intro χ μ hμ P Θ hP hχ hΘ
  let L (g : normOne D.rationalInvolution) := 1 + Real.log (harrisNormOneSquaredHeight D C g)
  let W (g : normOne D.rationalInvolution) :=
    Real.sqrt (harrisAbsoluteWeylDiscriminant D C g.val) * ‖Θ g.val‖
  let J := Fin (Fintype.card (E →+* ℝ))
  let re : (E →+* ℝ) ≃ J := Fintype.equivFin (E →+* ℝ)
  let l := Fintype.card (J × Fin (r + 2))
  have hl : 0 < l := Fintype.card_pos_iff.mpr ⟨(re C.distinguished, 0)⟩
  let m := l - 1
  have hm : l = m + 1 := by dsimp [m]; omega
  let eEll : Fin l ≃ J × Fin (r + 2) := (Fintype.equivFin _).symm
  let e : Fin (m + 1) ≃ J × Fin (r + 2) := (Fintype.equivFinOfCardEq hm).symm
  let eSplit := e.trans (Equiv.swap (e 0) (re C.distinguished, 0))
  have he : eSplit 0 = (re C.distinguished, 0) := Equiv.swap_apply_left _ _
  let X := harrisNormOneSplitGenerator D C re eSplit
  have hunitary : ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ g : normOne D.rationalInvolution,
      g ∈ normOneUnitary D.rationalInvolution →
      IsRegularSemisimple D C g.val → W g ≤ B * L g ^ N := by
    obtain ⟨B₀, hB₀, hell⟩ := harrisNormOneUniformEllipticBound D C re eEll χ μ hμ P Θ hP hχ hΘ
    let z : (E →+* ℝ) → Fin (r + 2) → ℂ := fun _ _ => 1
    have hb : normOneConjugatedMatrixRealization D C (harrisNormOneWittCoordinates r C.distinguished)
        (1 : normOne D.rationalInvolution) = fun v => Matrix.diagonal (z v) := by
      funext v
      simp [z, Matrix.diagonal_one]
    have hz (v : (E →+* ℝ)) (i : Fin (r + 2)) : ‖z v i‖ = 1 := norm_one
    obtain ⟨B₁, N, hB₁, hsplit⟩ := harrisNormOneUniformSplitBound D C re eSplit
      χ μ hμ P Θ hP hχ hΘ he 1 z hb hz (fun _ _ _ _ => rfl)
    let c := (1 + Real.log (r + 2 : ℕ)) ^ N
    have hc : 0 ≤ c := by
      apply pow_nonneg
      exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega)))
    refine ⟨B₀ + B₁ * c, N, add_nonneg hB₀ (mul_nonneg hB₁ hc), fun g hU hg => ?_⟩
    rcases harrisNormOneUnitaryCartanCover D C re eEll eSplit he g hU hg with
      ⟨x, hx, hgy⟩ | ⟨t, x, ht, hx, hgy⟩
    · obtain ⟨hy, hW⟩ := regularWeight_conj D C χ μ hμ P Θ hχ hΘ hg hgy
      dsimp only [W]
      rw [hW]
      calc
        _ ≤ B₀ := hell x hx hy
        _ ≤ B₀ + B₁ * c := le_add_of_nonneg_right (mul_nonneg hB₁ hc)
        _ ≤ (B₀ + B₁ * c) * L g ^ N :=
          le_mul_of_one_le_right (add_nonneg hB₀ (mul_nonneg hB₁ hc))
            (one_le_pow₀ (one_le_logHeight D C g))
    · let y := (1 : normOne D.rationalInvolution) * harrisNormOneMatrixExponential D C (X (Fin.cons t x))
      have hgy' : IsConj g.val y.val := by simpa [y, X] using hgy
      obtain ⟨hy, hW⟩ := regularWeight_conj D C χ μ hμ P Θ hχ hΘ hg hgy'
      dsimp only [W]
      rw [hW]
      calc
        _ ≤ B₁ * (1 + t) ^ N := hsplit t ht x hx hy
        _ ≤ B₁ * (c * L g ^ N) := mul_le_mul_of_nonneg_left
          (split_pow_le_logHeight D C re eSplit he g 1 t ht.le x z hb (hz C.distinguished 0) hgy' N) hB₁
        _ ≤ (B₀ + B₁ * c) * L g ^ N := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀)
            (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_logHeight D C g)) N)
  have hnegative : ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ g : normOne D.rationalInvolution,
      multiplier D.rationalInvolution g.val = -1 → IsRegularSemisimple D C g.val → W g ≤ B * L g ^ N := by
    by_cases h : ∃ g : (normOne D.rationalInvolution), multiplier D.rationalInvolution g.val = -1
    · obtain ⟨g, hg⟩ := h
      obtain ⟨hr, hplace⟩ := harris_rank_two_of_multiplier_eq_neg_one D C hg
      have hr' : r = 0 := by omega
      subst r
      obtain ⟨b, hb, hcover⟩ := harrisNormOneNegativeCartanCover D C re eSplit hplace he
      obtain ⟨B, N, hB, hbound⟩ := harrisNormOneRankTwoTranslatedCartanBound D C re eSplit
        hplace he χ μ hμ P Θ hP hχ hΘ b hb
      let c := (1 + Real.log (0 + 2 : ℕ)) ^ N
      have hc : 0 ≤ c := by
        apply pow_nonneg
        exact add_nonneg zero_le_one (Real.log_nonneg (by norm_num))
      refine ⟨B * c, N, mul_nonneg hB hc, fun g hg hreg => ?_⟩
      obtain ⟨t, x, ht, hx, hgy⟩ := hcover g hg hreg
      obtain ⟨hy, hW⟩ := regularWeight_conj D C χ μ hμ P Θ hχ hΘ hreg hgy
      have hz : ‖harrisRankTwoWittSigns 0‖ = 1 := by simp [harrisRankTwoWittSigns]
      dsimp only [W]
      rw [hW]
      calc
        _ ≤ B * (1 + t) ^ N := hbound t ht x hx hy
        _ ≤ B * (c * L g ^ N) := mul_le_mul_of_nonneg_left
          (split_pow_le_logHeight D C re eSplit he g b t ht x _ hb hz hgy N) hB
        _ = _ := (mul_assoc _ _ _).symm
    · exact ⟨0, 0, le_rfl, fun g hg _ => (h ⟨g, hg⟩).elim⟩
  obtain ⟨Bpos, Npos, hBpos, hpos⟩ := hunitary
  obtain ⟨Bneg, Nneg, hBneg, hneg⟩ := hnegative
  let B := Bpos + Bneg + 1
  let N := max Npos Nneg
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B, N, hB, fun g hg => ?_⟩
  have hraise (Q : ℝ) (k : ℕ) (hQ : Q ≤ B) (hk : k ≤ N) : Q * L g ^ k ≤ B * L g ^ N := by
    have hL := one_le_logHeight D C g
    exact mul_le_mul hQ (pow_le_pow_right₀ hL hk) (by positivity) hB.le
  rcases normOneMultiplier_eq_one_or_neg_one D.rationalInvolution g with hsign | hsign
  · have hU : g ∈ normOneUnitary D.rationalInvolution := Units.val_eq_one.mp hsign
    exact (hpos g hU hg).trans (hraise Bpos Npos (by dsimp [B]; linarith) (le_max_left _ _))
  · have hν : multiplier D.rationalInvolution g.val = -1 := Units.ext hsign
    exact (hneg g hν hg).trans (hraise Bneg Nneg (by dsimp [B]; linarith) (le_max_right _ _))

theorem harrisNormOneTemperedCharacterGrowth :
    HarrisNormOneTemperedCharacterGrowthStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hχ hΘ
  obtain ⟨B, N, hB, hbound⟩ :=
    harrisNormOneRegularTemperedCharacterGrowth D C χ μ hμ P Θ hP hχ hΘ
  refine ⟨(N : ℝ), B, hB, fun g => ?_⟩
  rw [Real.rpow_natCast]
  by_cases hg : IsRegularSemisimple D C g.val
  · exact hbound g hg
  · have hΔ : harrisAbsoluteWeylDiscriminant D C g.val = 0 := by
      by_contra hne
      exact hg ((harrisAbsoluteWeylDiscriminant_ne_zero_iff D C g.val).mp hne)
    rw [hΔ, Real.sqrt_zero, zero_mul]
    exact mul_nonneg hB.le (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_logHeight D C g)) _)

end Langlands.Shimura.KottwitzReal
