import Langlands.Analysis.HeightProfileDetection
import Langlands.Global.GeneralLinearResidualTwoBlockHeckeProfile
import Langlands.Global.GeneralLinearResidualBlockSwapPacketClasses

/-! # Two-block Speh classes from a nonzero packet functional -/

noncomputable section

set_option autoImplicit false
open MeasureTheory NumberField
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Global.GeneralLinearResidual

open Langlands.Analysis Langlands.Unramified Langlands.Automorphic
open CuspidalPairEisenstein AdelicGroupPoints
open Langlands.Automorphic.DiscreteHeckeIsolation (blockSwapLineClass spehBlockCharacter
  blockSwapLineClass_multiset_of_residue)

local notation "P" => smoothHeightProfiles
local notation "X" => (Fin 1 → ℝ)
local notation "freq" => (fun x : X => 2 * Real.pi * x 0)

variable (r t : ℕ) (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ)
    {p : ℕ} [Fact p.Prime] (K : PadicField p) (A : Eigenvalues ((r + t + 1) + 1))

local notation "J" => Fin ((r + t + 1) + 2)

/-- The finite translations for a Hecke difference, acting on the submodule
of smooth compact profiles. -/
def twoBlockProfileDifference (i : J) (f : P) : P :=
  ⟨twoBlockHeckeProfile r t a q K A i f.val,
    contDiff_twoBlockHeckeProfile r t a q K A i f.property.1,
    hasCompactSupport_twoBlockHeckeProfile r t a q K A i f.property.2⟩

theorem heightProfileEval_twoBlockProfileDifference (i : J) (f : P) (z : ℂ) :
    heightProfileEval z (twoBlockProfileDifference r t a q K A i f) =
      twoBlockHeckeDifference r t a q K A i z * heightProfileEval z f := by
  rw [heightProfileEval_eq, heightProfileEval_eq]
  exact compactHeightLaplace_twoBlockHeckeProfile r t a q K A i f.property.1.continuous f.property.2 z

private theorem heckeDifference_bound :
    ∃ R : ℝ, ∀ y : ℝ, ∑ i, ‖twoBlockHeckeDifference r t a q K A i (y * Complex.I)‖ ^ 2 ≤ R := by
  obtain ⟨R, hR⟩ := exists_standardHeckeScalar_sq_bound K A
    (∏ j : Σ i, Fin (1 * twoBlockRanks r t i), (1 + ‖(a j.1 j.2 : ℂ)‖))
  refine ⟨R, fun y => hR (twoBlockLineEigenvalues r t a q (y * Complex.I)) ?_⟩
  have he := eulerCoefficientBound_twoBlockLineEigenvalues r t a q (fun _ => y / (2 * Real.pi))
  rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at he
  exact he.le

/-- Detection from a bound on the profiles for which the source residue vanishes. -/
theorem twoBlockProfile_detection {W : Type*} [Fintype W] (hq : 1 < q)
    {v : W → X → ℝ} {k : W → X → ℂ} {c : ℂ} {C : ℝ} {L : P →ₗ[ℂ] ℂ}
    (hi : ∀ w f, Integrable (heightAxisDensity freq (v w) (k w) f))
    (hL : ∀ i f, L (twoBlockProfileDifference r t a q K A i f) = 0)
    (hgram : ∀ f, c * heightProfileEval 1 f = 0 →
      ‖L f‖ ^ 2 ≤ C * ‖∑ w, ∫ x, heightAxisDensity freq (v w) (k w) f x‖)
    {f : P} (hne : L f ≠ 0) : c ≠ 0 ∧ twoBlockLineEigenvalues r t a q 1 = A ∧
      ∃ b : ℂ, L = b • heightProfileEval 1 := by
  obtain ⟨R, hR⟩ := heckeDifference_bound r t a q K A
  have hu : ∀ᵐ x : X, ∃ i, twoBlockHeckeDifference r t a q K A i (freq x * Complex.I) ≠ 0 := by
    filter_upwards [ae_twoBlockLineEigenvalues_ne r t a q hq A] with x hx
    by_contra! h
    exact hx (eq_of_standardHeckeScalar_eq K fun i => sub_eq_zero.mp (h i))
  obtain ⟨hc, _, he, hl⟩ := heightProfileFunctional_detection
    (heightProfileEval_twoBlockProfileDifference r t a q K A) hR hu hi hL hgram hne
  exact ⟨hc, eq_of_standardHeckeScalar_eq K fun i => sub_eq_zero.mp (he i), hl⟩

variable {b : ℕ} (i : Fin b) (D : Fin b → Fin 1 → ℝ) (M : ℂ → ℂ) (c : ℂ)

private def axisKernel (w : Fin b) (x : X) : ℂ :=
  (if w = i then M else fun _ => c) (freq x * Complex.I)

private theorem density_eq (w : Fin b) (f : P) :
    heightAxisDensity freq (fun x => freq x * D w 0) (axisKernel i M c w) f =
      blockSwapImaginaryIntegrand i D M c f.val f.val w := by
  funext x
  have he : compactHeightSpectralCoefficient f.val 0 x =
      heightProfileEval (freq x * Complex.I) f := by
    rw [heightProfileEval_eq, compactHeightSpectralCoefficient]
    congr 1
    funext j
    simp [shiftedHeightParameter, Subsingleton.elim j (0 : Fin 1)]
  have hw : (fun j => -conj ((freq x * Complex.I) * (D w j : ℂ))) =
      (fun _ : Fin 1 => ((freq x * D w 0 : ℝ) : ℂ) * Complex.I) := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [Complex.ofReal_mul (freq x) (D w 0)]
    ring
  have hweight := blockSwapContourWeight_eq_conj_coefficients f.val f.val
    (fun j => (D w j : ℂ)) 0 x
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_add] at hweight
  rw [he, hw, ← heightProfileEval_eq, map_mul, Complex.conj_conj] at hweight
  simp only [blockSwapImaginaryIntegrand, blockSwapGramLineValue, Complex.ofReal_zero,
    zero_add, Pi.mul_apply, hweight, heightAxisDensity, axisKernel]

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

set_option maxHeartbeats 900000 in
/-- Under a diagonal packet formula and the Hecke annihilation property
of a nonzero pairing, the two cuspidal classes form the length-two Speh
multiset. At the given place the pole parameter has exactly the prescribed
Satake multiset. The pairing is proportional to Laplace evaluation at one. -/
theorem twoBlock_speh_of_packet_pairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (hq : 1 < q)
    {g : ℂ → ℂ} {s : ℝ} (h : HasBlockSwapGramShift g M (IsBlockSwapSelfPair T T') s)
    (U : P →ₗ[ℂ] E) (d : ℂ)
    (hgram : ∀ f : P, ⟪U f, U f⟫_ℂ =
      d * (∑ w, ∫ x, blockSwapImaginaryIntegrand i D M c f.val f.val w x) +
      d * conj (blockSwapContourWeight f.val f.val (fun j => (D i j : ℂ)) 1 *
        rightHalfPlanePoleNumerator M 1))
    (x : E) (hL : ∀ j f, ⟪x, U (twoBlockProfileDifference r t a q K A j f)⟫_ℂ = 0)
    {f : P} (hne : ⟪x, U f⟫_ℂ ≠ 0) :
    r = t ∧ Finset.univ.val.map (blockSwapLineClass T T' 1) =
      Finset.univ.val.map (fun j : Fin 2 =>
        (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 j)).isoClass⟩ :
          PositiveRankCuspidalClass F)) ∧
      twoBlockLineEigenvalues r t a q 1 = A ∧
      ∃ α : ℂ, ∀ u : P, ⟪x, U u⟫_ℂ = α * heightProfileEval 1 u := by
  let L := (innerSL ℂ x).toLinearMap.comp U
  let v (w : Fin b) (y : X) := freq y * D w 0
  have hi (w : Fin b) (u : P) :
      Integrable (heightAxisDensity freq (v w) (axisKernel i M c w) u) := by
    unfold v
    rw [density_eq]
    exact integrable_blockSwapImaginaryIntegrand i D h c u.property.1 u.property.2
      u.property.1 u.property.2 w
  have hbound (u : P) (hu : rightHalfPlanePoleNumerator M 1 * heightProfileEval 1 u = 0) :
      ‖L u‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖d‖ *
        ‖∑ w, ∫ y, heightAxisDensity freq (v w) (axisKernel i M c w) u y‖ := by
    have hz : blockSwapContourWeight u.val u.val (fun j => (D i j : ℂ)) 1 *
        rightHalfPlanePoleNumerator M 1 = 0 := by
      rw [blockSwapContourWeight, ← heightProfileEval_eq, mul_comm _ (rightHalfPlanePoleNumerator M 1),
        ← mul_assoc, hu, zero_mul]
    have he := hgram u
    rw [hz, map_zero, mul_zero, add_zero] at he
    have he' : ‖U u‖ ^ 2 = ‖⟪U u, U u⟫_ℂ‖ := by
      simp [inner_self_eq_norm_sq_to_K]
    change ‖⟪x, U u⟫_ℂ‖ ^ 2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x (U u)) 2).trans ?_
    rw [mul_pow, he', he, norm_mul, mul_assoc]
    unfold v
    simp only [density_eq, le_refl]
  obtain ⟨hc, hA, α, he⟩ := twoBlockProfile_detection r t a q K A hq hi
    (L := L) hL hbound (f := f) hne
  obtain ⟨hrt, hclasses⟩ := blockSwapLineClass_multiset_of_residue h hc
  exact ⟨hrt, hclasses, hA, α, fun u => DFunLike.congr_fun he u⟩

end Langlands.Global.GeneralLinearResidual
