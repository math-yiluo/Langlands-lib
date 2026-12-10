import Langlands.Shimura.PEL.HarrisKottwitzRankTwoExchange
import Langlands.Shimura.PEL.HarrisNormOneConcreteCartanCoordinates
import Langlands.Shimura.PEL.HarrisNonEllipticSingleClass
import Langlands.Shimura.Unitary.SignatureEllipticStandardFrame

/-! # The translated split Cartan for multiplier minus one in rank two -/

noncomputable section

open Algebra Matrix NumberField Set
open Langlands.Algebra.RankOneMatrix Langlands.Analysis
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)
  {m : ℕ} (eSplit : Fin (m + 1) ≃ J × Fin 2)

local notation "σ" => D.rationalInvolution
local notation "I" => E →+* ℝ
local notation "G₁" => normOne σ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "d₀" => C.distinguished
local notation "B" => harrisWittMatrixUnit 0
local notation "s" => harrisNormOneWittCoordinates 0 d₀
local notation "δ" => normOneConjugatedMatrixRealization D C
local notation "exp₁" => harrisNormOneMatrixExponential D C
local notation "X" => harrisNormOneSplitGenerator D C re eSplit

/-- The diagonal of the coordinate exchange in the rank-two Witt basis. -/
def harrisRankTwoWittSigns (i : Fin 2) : ℂ := if i = 0 then 1 else -1

private theorem exchange_mul_wittBasis : (!![0, 1; 1, 0] : Mat) * (B : Mat) =
    (B : Mat) * diagonal harrisRankTwoWittSigns := by
  have hvec (x : Fin 2 → ℂ) : (B : Mat) *ᵥ x = wittBasis (harrisWitt_indices_ne 0) x := by
    change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
      (wittBasis (harrisWitt_indices_ne 0)).toLinearMap) x = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have hmat : (B : Mat) = !![1, 1; 1, -1] := by
    ext i j
    have h := congrFun (hvec (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at h
    fin_cases i <;> fin_cases j <;> simpa [Matrix.col_apply, wittBasis, Pi.single_apply, Fin.last] using h
  rw [hmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, harrisRankTwoWittSigns]

private theorem rankTwo_wittRealization (y : G₁) :
    (δ s y) d₀ = (B⁻¹ : Matˣ).val * pointMatrices D C y.val d₀ * (B).val := by
  rw [normOneConjugatedMatrixRealization_apply]
  change (↑(if d₀ = d₀ then B⁻¹ else (1 : Matˣ)) : Mat) * pointMatrices D C y.val d₀ *
    (↑((if d₀ = d₀ then B⁻¹ else (1 : Matˣ))⁻¹) : Mat) = _
  rw [ite_eq_left rfl, inv_inv]

private theorem ordered_eigenframe (M : Mat) (hss : Module.End.IsSemisimple M.toLin')
    (hM : Mᴴ * signatureMatrix 2 1 * M = ((-1 : ℝ) : ℂ) • signatureMatrix 2 1) :
    ∃ (U : Matˣ) (z : Fin 2 → ℂ), M * U.val = U.val * diagonal z ∧
      1 ≤ ‖z 0‖ ∧ star (z 0) * z 1 = -1 := by
  obtain ⟨U₀, z₀, hU₀⟩ := exists_eigenframe_of_isSemisimple M hss
  let e : Equiv.Perm (Fin 2) := if ‖z₀ 1‖ ≤ ‖z₀ 0‖ then Equiv.refl _ else Equiv.swap 0 1
  let z := z₀ ∘ e
  let U := U₀ * signaturePermutationUnit e
  have hU : M * U.val = U.val * diagonal z := by
    change M * (U₀.val * (signaturePermutationUnit e).val) = _
    rw [← mul_assoc, hU₀, mul_assoc, diagonal_mul_signaturePermutationUnit, ← mul_assoc]
    rfl
  have horder : ‖z 1‖ ≤ ‖z 0‖ := by
    by_cases h : ‖z₀ 1‖ ≤ ‖z₀ 0‖
    · simp [z, e, h]
    · simpa [z, e, h] using (le_of_not_ge h)
  obtain ⟨i, hi, -, -, hp, -⟩ := exists_hyperbolic_partner (r := 1) (le_refl 2)
    (by norm_num : (-1 : ℝ) ≠ 0) hM U hU
    (show Complex.normSq (z 0) ≠ -1 by linarith [Complex.normSq_nonneg (z 0)])
  have hi' : i = 1 := by fin_cases i <;> simp_all
  have hp' : star (z 0) * z 1 = -1 := by simpa [hi'] using hp
  have hnorm : ‖z 0‖ * ‖z 1‖ = 1 := by simpa [norm_mul] using congrArg norm hp'
  refine ⟨U, z, hU, ?_, hp'⟩
  by_contra! h
  have ha := norm_nonneg (z 0)
  nlinarith [mul_le_mul_of_nonneg_left horder ha, mul_nonneg (sub_nonneg.mpr h.le) ha]

/-- With one real place in rank two, a fixed exchange translates the split Cartan
onto representatives of all regular negative-multiplier conjugacy classes. -/
def HarrisNormOneNegativeCartanCoverStatement : Prop :=
  (∀ v : I, v = d₀) → eSplit 0 = (re d₀, 0) →
  ∃ b : G₁, δ s b = (fun _ => diagonal harrisRankTwoWittSigns) ∧
    ∀ g : G₁, multiplier σ g.val = -1 → IsRegularSemisimple D C g.val →
    ∃ (t : ℝ) (x : Fin m → ℝ), 0 ≤ t ∧ (∀ i, |x i| < 2 * Real.pi) ∧
      IsConj g.val (b * exp₁ (X (Fin.cons t x))).val

theorem harrisNormOneNegativeCartanCover : HarrisNormOneNegativeCartanCoverStatement D C re eSplit := by
  intro hplace he
  obtain ⟨b₀, hb₀, hbmat⟩ := harrisRankTwoExchange D C hplace
  let b : G₁ := ⟨b₀, by
    change (multiplier σ b₀) ^ 2 = 1
    rw [hb₀]
    simp⟩
  have hb : δ s b = fun _ => diagonal harrisRankTwoWittSigns := by
    funext v
    rw [hplace v, rankTwo_wittRealization D C]
    change (B⁻¹ : Matˣ).val * pointMatrices D C b₀ d₀ * (B).val = Matrix.diagonal _
    rw [hbmat, mul_assoc, exchange_mul_wittBasis, ← mul_assoc, (B).inv_mul, one_mul]
  refine ⟨b, hb, fun g hg hreg => ?_⟩
  let M := pointMatrices D C g.val d₀
  have hss : Module.End.IsSemisimple M.toLin' := hreg.isSemisimple D C d₀
  have hM : Mᴴ * signatureMatrix 2 1 * M = ((-1 : ℝ) : ℂ) • signatureMatrix 2 1 := by
    simpa [M, hg] using conjTranspose_pointMatrices_similitude D C g.val d₀
  obtain ⟨U, z, hU, hnorm, hpair⟩ := ordered_eigenframe M hss hM
  let t := Real.log ‖z 0‖
  let θ := Complex.arg (z 0)
  let ω := Complex.exp ((θ : ℂ) * Complex.I)
  let x : Fin m → ℝ := fun _ => θ
  have hnormpos : 0 < ‖z 0‖ := zero_lt_one.trans_le hnorm
  have hfirst : (Real.exp t : ℂ) * ω = z 0 := by
    change (Real.exp (Real.log ‖z 0‖) : ℂ) * ω = _
    rw [Real.exp_log hnormpos]
    exact Complex.norm_mul_exp_arg_mul_I _
  have hω : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  have hsecond : (Real.exp (-t) : ℂ) * -ω = z 1 := by
    have hreal : star (Real.exp t : ℂ) = (Real.exp t : ℂ) := Complex.conj_ofReal _
    apply mul_left_cancel₀ (a := star (z 0)) (by simp [norm_pos_iff.mp hnormpos])
    calc
      star (z 0) * ((Real.exp (-t) : ℂ) * -ω) =
          ((Real.exp t : ℂ) * (Real.exp (-t) : ℂ)) * (star ω * -ω) := by
        rw [← hfirst, star_mul, hreal]
        ring
      _ = -1 := by
        rw [mul_neg, hω, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
      _ = star (z 0) * z 1 := hpair.symm
  have hindex : eSplit.symm (re d₀, 1) ≠ 0 := by
    intro h
    have heq : (re d₀, (1 : Fin 2)) = (re d₀, 0) := by rw [← he, ← h, eSplit.apply_symm_apply]
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd heq)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hindex
  have hangle (i : Fin 2) : harrisNormOneSplitAngles D C re eSplit x d₀ i = θ := by
    have hlast : Fin.last 1 = (1 : Fin 2) := rfl
    fin_cases i <;>
      simp [harrisNormOneSplitAngles, harrisSplitCartanPhases_apply, hlast, ← hj, x]
  let y := b * exp₁ (X (Fin.cons t x))
  let Y := pointMatrices D C y.val d₀
  have hy : (B⁻¹ : Matˣ).val * Y * (B).val = diagonal z := by
    have hdiag := congrFun (harrisNormOneSplitPoint_diagonal D C re eSplit he b _ hb t x) d₀
    rw [rankTwo_wittRealization D C] at hdiag
    refine hdiag.trans ?_
    apply congrArg diagonal
    funext i
    rw [hangle]
    have hlast : Fin.last 1 = (1 : Fin 2) := rfl
    fin_cases i
    · simpa [rankOneVandermondeWeights, harrisRankTwoWittSigns, ω] using hfirst
    · simpa [rankOneVandermondeWeights, hlast, harrisRankTwoWittSigns, ω] using hsecond
  have hY : Y * (B).val = (B).val * diagonal z := by
    rw [← hy, ← mul_assoc, ← mul_assoc, (B).mul_inv, one_mul]
  have hYν : multiplier σ y.val = -1 := by
    have heν : multiplier σ (exp₁ (X (Fin.cons t x))).val = 1 := by
      rw [harrisNormOneSplitExponential_eq_chart]
      exact ((D.harrisNormOneGroupChart C).symm
        ((harrisUnitaryReindex re d₀).symm (harrisSplitCartan 0 J (re d₀)
          (harrisCartanParameterReindex eSplit (Fin.cons t x))))).property
    change multiplier σ (b₀ * (exp₁ (X (Fin.cons t x))).val) = -1
    rw [map_mul, hb₀, heν, mul_one]
  have hYform : Yᴴ * signatureMatrix 2 1 * Y = ((-1 : ℝ) : ℂ) • signatureMatrix 2 1 := by
    simpa [Y, hYν] using conjTranspose_pointMatrices_similitude D C y.val d₀
  have hUi : (U⁻¹ : Matˣ).val * M = diagonal z * (U⁻¹ : Matˣ).val := by
    calc
      _ = (U⁻¹ : Matˣ).val * (M * U.val) * (U⁻¹ : Matˣ).val := by
        rw [mul_assoc, mul_assoc, U.mul_inv, mul_one]
      _ = _ := by rw [hU, ← mul_assoc (U⁻¹ : Matˣ).val, U.inv_mul, one_mul]
  have hQ : SemiconjBy ((B * U⁻¹ : Matˣ) : Mat) M Y := by
    change ((B).val * (U⁻¹ : Matˣ).val) * M = Y * ((B).val * (U⁻¹ : Matˣ).val)
    rw [mul_assoc, hUi, ← mul_assoc, ← mul_assoc, hY]
  have hroot : z 0 ∈ M.charpoly.roots := by
    rw [charpoly_roots_eq_of_mul_eq_diagonal M U z hU, Multiset.mem_map]
    exact ⟨0, by simp, rfl⟩
  obtain ⟨k, hk⟩ := exists_signatureUnitary_semiconj (r := 1) (le_refl 2)
    (by norm_num : (-1 : ℝ) ≠ 0) hM hYform hss (B * U⁻¹) hQ
    (Or.inr ⟨z 0, hroot, by linarith [Complex.normSq_nonneg (z 0)]⟩)
  refine ⟨t, x, Real.log_nonneg hnorm, fun i => ?_, ?_⟩
  · exact (Complex.abs_arg_le_pi (z 0)).trans_lt (by linarith [Real.pi_pos])
  · apply isConj_of_placewise_signatureUnitary D C
    intro v
    rw [hplace v, ite_eq_left rfl]
    exact ⟨k, hk⟩

end Langlands.Shimura.KottwitzReal
