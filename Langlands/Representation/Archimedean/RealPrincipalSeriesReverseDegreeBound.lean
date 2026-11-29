import Langlands.Representation.Archimedean.RealPrincipalSeriesBanachPairing
import Langlands.Representation.Archimedean.RealPrincipalSeriesDegreeBound

/-! # A reverse degree estimate for the compact profile of a real embedding -/

noncomputable section

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean MeasureTheory
open Langlands.Global.RankinSelbergGlobal
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors OrthogonalFinitePolynomial RealStandardCompactBanach

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV uE

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "K" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "I" n:max => matrixModel ℝ n
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "KF" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation:max "ε" n:max R:max => derivativeCLM (I n) R []
local notation "P" rank:max ds:max => RealStandardCompactBanach.representation (n := rank) ds

private theorem inverse_signCharacter {n : ℕ} (cs : List RealCharacterData) (x : Fin n → ℤˣ) :
    RealStandardCompactDirac.signCharacter (cs.map RealBlock.character) x =
      (RealStandardCompactDirac.signCharacter ((cs.map RealCharacterData.inverse).map RealBlock.character) x)⁻¹ := by
  let a := RealStandardCompactDirac.signCharacter (cs.map RealBlock.character) x
  let b := RealStandardCompactDirac.signCharacter ((cs.map RealCharacterData.inverse).map RealBlock.character) x
  have hab : b * a = 1 := by
    dsimp only [a, b, RealStandardCompactDirac.signCharacter]
    rw [← Finset.prod_mul_distrib]
    simp only [realPositionCharacter_map_inverse_mul, Finset.prod_const_one]
  have hb : b ≠ 0 := fun h => by simp [h] at hab
  change a = b⁻¹
  calc
    a = b⁻¹ * (b * a) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    _ = b⁻¹ := by rw [hab, mul_one]

private theorem emptyWord_representation {n : ℕ} {E : Type uE}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : G n →* (E →L[ℂ] E)) (g : G n) (x : D n R) :
    (ε n R) (DerivativeSmoothVectors.representation (I n) R g x) = R g ((ε n R) x) := by
  simp only [derivativeCLM_apply, iteratedLieDerivative_nil, toSmooth_representation,
    smoothRepresentation_apply]

/-- The sup norm of a scalar compact profile is bounded by the original Banach norm
times a polynomial on each compact entry-degree layer. -/
def RealPrincipalSeriesReverseDegreeBoundStatement : Prop :=
  RealStandardCompactDirac.RealStandardCompactDiracStatement → RealPrincipalSeriesWordBoundStatement.{uE} →
  ∀ (r : ℕ) (cs : List RealCharacterData), cs.length = r + 1 →
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (K (r + 1)) V)
      (π : (ℂ ⊗[ℝ] M (r + 1)) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (R : G (r + 1) →* (E →L[ℂ] E)) (a : V →ₗ[ℂ] D (r + 1) R)
      (B : V →ₗ[ℂ] KF (r + 1) (cs.map RealBlock.character)),
      IsRealGKModule (r + 1) ρ π → IsAdmissibleGKModule ρ →
      IsContinuousRepresentation R → Function.Injective a →
      IsSmoothGKIntertwiner ℝ (r + 1) R ρ π a →
      DenseRange ((ε (r + 1) R).toLinearMap.comp a) →
      IsRealStandardEmbedding (r + 1) ρ π (cs.map RealBlock.character) B →
      ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (v : V),
        compactFiniteProfile (cs.map RealBlock.character) (B v) ∈ continuousDegree (r + 1) N →
        ‖compactFiniteProfile (cs.map RealBlock.character) (B v)‖ ≤
          C * (1 + (N : ℝ)) ^ d * ‖(ε (r + 1) R) (a v)‖

set_option maxHeartbeats 1400000 in
theorem realPrincipalSeriesReverseDegreeBound : RealPrincipalSeriesReverseDegreeBoundStatement.{uV, uE} := by
  intro hDirac hWord r cs hcs V _ _ ρ π E _ _ _ R a B hgk hadm hR haInj ha hDense hB
  let n := r + 1
  let ds := cs.map RealBlock.character
  let invCs := cs.map RealCharacterData.inverse
  let es := invCs.map RealBlock.character
  let Q := NormContinuousDual.representation R
  obtain ⟨T, hTG, hTE⟩ := RealPrincipalSeriesBanachPairing.realPrincipalSeriesBanachPairing
    hWord r cs hcs V ρ π E R a B hgk hadm hR haInj ha hDense hB
  have hcs' : invCs.length = n := by simpa only [invCs, List.length_map, n] using hcs
  obtain ⟨ξ, -, B₀, δ, e, hB₀, hδ, diag, b, htest⟩ := hDirac r invCs hcs'
  let seed := derivativeEquiv es ξ
  let L := ((ε n Q) (T seed)).val
  obtain ⟨A, hA, hLip⟩ := orthogonalPolynomialLipschitz n
  obtain ⟨C₀, d, hC₀, hGrowth⟩ := exists_norm_le_unitHeight_pow ℝ n R hR
  have hHeight : Continuous (fun x : K n => unitHeight (A := M n) (Unitary.toUnits x)) :=
    continuous_unitHeight.comp (continuous_unitary_toUnits (N := n))
  obtain ⟨U₀, hU₀⟩ := isCompact_univ.exists_bound_of_continuousOn hHeight.continuousOn
  let U := max 1 U₀
  have hU : 0 ≤ U := zero_le_one.trans (le_max_left _ _)
  have hU' (k : K n) : unitHeight (A := M n) (Unitary.toUnits k) ≤ U := by
    have hk : |unitHeight (A := M n) (Unitary.toUnits k)| ≤ U₀ := by
      simpa only [Real.norm_eq_abs] using hU₀ k (Set.mem_univ k)
    exact (le_abs_self _).trans (hk.trans (le_max_right _ _))
  obtain ⟨S, j, hS, hSmall⟩ := exists_polynomial_scale
    (mul_pos hB₀ (show 0 < 1 + A * U by positivity)) hδ
  let q := e * d + e
  let C := ‖L‖ * C₀ * (B₀ * U) ^ d * B₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨2 * C * S ^ q, j * q, by positivity, fun N v hv => ?_⟩
  let p := 1 + (N : ℝ)
  let t := S * p ^ j
  obtain ⟨ht, hsmall⟩ := hSmall N
  let g : G n := Iwasawa.diagonalUnits (diag t)
  let κ := RealStandardCompactDirac.compactFunction es (b t) g ξ
  let φ := compactFiniteProfile ds (B v)
  let z := (b t) • DerivativeSmoothVectors.representation (I n) (P n es) g seed
  let w := (ε n R) (a v)
  obtain ⟨-, hgt, hbt, hD⟩ := htest t ht
  have hp : 1 ≤ p := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have htn : 0 ≤ t := zero_le_one.trans ht
  have hz : ((ε n (P n es)) z).val = κ := by
    have hseed : (ε n (P n es)) seed = embed es ξ :=
      toSmooth_derivativeEquiv (n := n) es ξ
    dsimp only [z]
    rw [map_smul, emptyWord_representation, hseed]
    rfl
  have hProfile (k x : K n) : compactFiniteProfile ds (B (ρ x v)) k = φ (k * x) := by
    have hb := hB.1 (RealPrincipalSeriesHilbert.orthogonalCompactEquiv n x) v
    change (B (ρ x v)).val = Whittaker.rightTranslation ℂ (G n) (Unitary.toUnits x) (B v).val at hb
    change (B (ρ x v)).val (Unitary.toUnits k) = (B v).val (Unitary.toUnits (k * x))
    rw [hb, map_mul]
    rfl
  have hSup : ‖φ‖ ≤ C * t ^ q * ‖w‖ + (1 / 2 : ℝ) * ‖φ‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    let ψ : C(K n, ℂ) := φ.comp ⟨fun k => k * x, continuous_id.mul continuous_const⟩
    let c := A * p ^ 2 * ‖φ‖ * U
    have hψ : ψ = compactFiniteProfile ds (B (ρ x v)) :=
      ContinuousMap.ext fun k => (hProfile k x).symm
    have hψcov : RealStandardCompactDirac.IsSignCompatible es ψ := by
      rw [hψ]
      intro y k
      change RealStandardCompactBanach.compactRestriction ds
        ⟨(B (ρ x v)).val, (B (ρ x v)).property.1⟩ (RealStandardCompactDirac.signMatrix y * k) = _
      rw [RealStandardCompactDirac.compactRestriction_signMatrix_mul, inverse_signCharacter cs]
      rfl
    have hψLip : RealStandardCompactDirac.IsMatrixLipschitz c ψ := by
      intro k l
      change ‖φ (k * x) - φ (l * x)‖ ≤ _
      have hx : ‖(x : M n)‖ ≤ U := (norm_val_le_unitHeight (Unitary.toUnits x)).trans (hU' x)
      have hmul : ‖(↑(k * x) : M n) - (↑(l * x) : M n)‖ ≤ ‖(k : M n) - (l : M n)‖ * U := by
        change ‖(k : M n) * (x : M n) - (l : M n) * (x : M n)‖ ≤ _
        rw [← sub_mul]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      calc
        _ ≤ A * p ^ 2 * ‖φ‖ * ‖(↑(k * x) : M n) - (↑(l * x) : M n)‖ :=
          hLip N φ (mem_continuousDegree.mp hv) (l * x) (k * x)
        _ ≤ A * p ^ 2 * ‖φ‖ * (‖(k : M n) - (l : M n)‖ * U) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := by dsimp [c]; ring
    have hψNorm : ‖ψ‖ ≤ ‖φ‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      fun k => φ.norm_coe_le_norm (k * x)
    have hψOne : ψ 1 = φ x := by change φ (1 * x) = _; rw [one_mul]
    have htestx := hD ψ c hψcov (by dsimp [c]; positivity) hψLip
    rw [hψOne] at htestx
    have herr : ‖RealStandardCompactDirac.haarPairing κ ψ - φ x‖ ≤ (1 / 2 : ℝ) * ‖φ‖ := by
      calc
        _ ≤ B₀ * t ^ (-δ) * (‖ψ‖ + c) := htestx
        _ ≤ B₀ * t ^ (-δ) * (p ^ 2 * ‖φ‖ + c) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_left (hψNorm.trans ?_) _) (by positivity)
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hp)
        _ = (B₀ * (1 + A * U) * t ^ (-δ) * p ^ 2) * ‖φ‖ := by dsimp [c]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    have heval : RealStandardCompactDirac.haarPairing κ ψ =
        b t * L (R (g⁻¹ * Unitary.toUnits x) w) := by
      have he := hTE z (ρ x v)
      change ((ε n Q) (T z)).val ((ε n R) (a (ρ x v))) =
        RealStandardCompactDirac.haarPairing ((ε n (P n es)) z).val (compactFiniteProfile ds (B (ρ x v))) at he
      rw [hz, ← hψ] at he
      rw [← he]
      have hQG : T (DerivativeSmoothVectors.representation (I n) (P n es) g seed) =
          DerivativeSmoothVectors.representation (I n) Q g (T seed) := hTG g seed
      dsimp only [z]
      rw [map_smul, hQG, map_smul, emptyWord_representation, ha.1, emptyWord_representation]
      change b t * L (R g⁻¹ (R (Unitary.toUnits x) w)) = _
      rw [map_mul, mul_apply_eq_comp]
    have hval : ‖RealStandardCompactDirac.haarPairing κ ψ‖ ≤ C * t ^ q * ‖w‖ := by
      have hheight : unitHeight (g⁻¹ * Unitary.toUnits x) ≤ (B₀ * t ^ e) * U := calc
        _ ≤ unitHeight g⁻¹ * unitHeight (Unitary.toUnits x) := unitHeight_mul_le _ _
        _ ≤ _ := by
          rw [unitHeight_inv]
          exact mul_le_mul hgt (hU' x) (zero_le_one.trans (one_le_unitHeight _)) (by positivity)
      rw [heval, norm_mul]
      calc
        _ ≤ ‖b t‖ * (‖L‖ * (‖R (g⁻¹ * Unitary.toUnits x)‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((R _).le_opNorm _) (norm_nonneg _))) (norm_nonneg _)
        _ ≤ (B₀ * t ^ e) * (‖L‖ * ((C₀ * ((B₀ * t ^ e) * U) ^ d) * ‖w‖)) := by
          gcongr
          exact (hGrowth _).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_unitHeight _)) hheight _) hC₀)
        _ = _ := by
          dsimp only [C, q]
          rw [show (B₀ * t ^ e) * U = (B₀ * U) * t ^ e by ring, mul_pow, ← pow_mul, pow_add]
          ring
    calc
      _ ≤ ‖RealStandardCompactDirac.haarPairing κ ψ‖ + ‖RealStandardCompactDirac.haarPairing κ ψ - φ x‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (RealStandardCompactDirac.haarPairing κ ψ)
          (RealStandardCompactDirac.haarPairing κ ψ - φ x)
      _ ≤ _ := add_le_add hval herr
  have heq : t ^ q = S ^ q * p ^ (j * q) := by dsimp [t]; rw [mul_pow, pow_mul]
  change ‖φ‖ ≤ 2 * C * S ^ q * p ^ (j * q) * ‖w‖
  calc
    _ ≤ 2 * (C * t ^ q * ‖w‖) := by linarith [hSup]
    _ = _ := by rw [heq]; ring

end Langlands.Archimedean
