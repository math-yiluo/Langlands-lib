import Langlands.Shimura.PEL.HarrisRealUnipotentChart
import Langlands.Shimura.Unitary.HarrisWittPositiveCoordinates

/-! # Coordinates on the real Witt radical -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct Matrix

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "Mid" => Middle a b
local notation "V" => (Mid → ℂ) × ℝ
local notation "B" => ℝ ⊗[ℚ] A
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "τ" => D.rationalInvolution.baseChange ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "π" => harrisRealParabolicProjection D C
local notation "𝔫" => harrisRealWittPositive D C
local notation "e" => D.realMatrixEquiv C
local notation "W" => harrisRealWittEvaluation D C
local notation "X" => harrisRealUnipotentExp D C
local notation "J" => signatureMatrix (r + 2) (r + 1)

private local instance : Fintype I := Fintype.ofFinite I

private theorem signature_skew_iff (M : Mat) :
    M + J * Mᴴ * J = 0 ↔ Mᴴ * J + J * M = 0 := by
  have h : J * (M + J * Mᴴ * J) = Mᴴ * J + J * M := by
    rw [mul_add, ← mul_assoc J, ← mul_assoc J J, signatureMatrix_sq, one_mul]
    exact add_comm _ _
  rw [← h]
  constructor
  · intro hM
    rw [hM, mul_zero]
  · intro hM
    have h' := congrArg (fun T : Mat => J * T) hM
    rwa [mul_zero, ← mul_assoc, signatureMatrix_sq, one_mul] at h'

/-- Every direction in the real positive Witt Lie algebra has infinitesimal
multiplier zero. -/
theorem lieMultiplier_harrisRealWittPositive (Y : 𝔫) :
    (τ).lieMultiplier D.injective_algebraMap_real Y.val = 0 := by
  have h : π (X Y).val = 1 := (X Y).property
  have hh := congrArg (fun x => (x.2.1.val : ℝ)) h
  change Real.exp ((τ).lieMultiplier D.injective_algebraMap_real Y.val) = 1 at hh
  exact Real.exp_injective (hh.trans Real.exp_zero.symm)

private theorem skew_harrisRealWittEvaluation (Y : 𝔫) :
    (W (Y.val : B))ᴴ * wittGram a b + wittGram a b * W (Y.val : B) = 0 := by
  let T := W (Y.val : B)
  let M := e (Y.val : B) d
  have hY := (τ).add_apply_eq_lieMultiplier D.injective_algebraMap_real Y.val
  rw [lieMultiplier_harrisRealWittPositive D C Y, map_zero] at hY
  have hM := congrArg (fun t => e t d) hY
  rw [map_add, D.realMatrixEquiv_involution, Pi.add_apply,
    harrisArchimedeanInvolution_apply_apply, map_zero, Pi.zero_apply] at hM
  simp only [harrisSignature, ite_true, Matrix.star_eq_conjTranspose] at hM
  change M + J * Mᴴ * J = 0 at hM
  have hT : wittConjugation hab T = M := (wittConjugation hab).apply_symm_apply _
  apply (wittConjugation_skew_iff hab T).mp
  rw [hT, signatureAt_last_eq_harrisSignature]
  exact (signature_skew_iff M).mp hM

private def coordinates : 𝔫 →ₗ[ℝ] V where
  toFun Y := (fun i => W (Y.val : B) i b, (W (Y.val : B) a b).im)
  map_add' Y Z := by
    change (fun i : Mid => W ((Y.val : B) + (Z.val : B)) i b,
      (W ((Y.val : B) + (Z.val : B)) a b).im) = _
    rw [map_add]
    rfl
  map_smul' t Y := by
    change (fun i : Mid => W (t • (Y.val : B)) i b, (W (t • (Y.val : B)) a b).im) = _
    rw [map_smul]
    exact Prod.ext rfl (Complex.smul_im t _)

private theorem wittEvaluation_eq_coordinates (Y : 𝔫) :
    W (Y.val : B) = wittPositiveMatrix a b (coordinates D C Y).1 (coordinates D C Y).2 :=
  eq_wittPositiveMatrix_of_mem_of_skew hab
    ((mem_harrisRealWittPositive_iff D C Y.val).mp Y.property).1
    (skew_harrisRealWittEvaluation D C Y)

private def coordinatesInverse (w : Mid → ℂ) (u : ℝ) : 𝔫 := by
  let T := wittPositiveMatrix a b w u
  let U : I → Mat := Pi.single d (wittConjugation hab T)
  let Y := (e).symm U
  have hY : e Y = U := (e).apply_symm_apply U
  have hτY : Y + τ Y = 0 := by
    apply (e).injective
    rw [map_add, D.realMatrixEquiv_involution, hY, map_zero]
    funext i
    rw [Pi.add_apply, harrisArchimedeanInvolution_apply_apply, Pi.zero_apply]
    by_cases hi : i = d
    · subst i
      simp only [U, Pi.single_eq_same, harrisSignature, ite_true, Matrix.star_eq_conjTranspose]
      change wittConjugation hab T + J * (wittConjugation hab T)ᴴ * J = 0
      apply (signature_skew_iff _).mpr
      rw [← signatureAt_last_eq_harrisSignature]
      exact (wittConjugation_skew_iff hab T).mpr (wittPositiveMatrix_skew hab w u)
    · simp [U, hi]
  let Y₀ : D.realLieAlgebra := ⟨Y, 0, by simpa only [map_zero] using hτY⟩
  refine ⟨Y₀, (mem_harrisRealWittPositive_iff D C Y₀).mpr ⟨?_, ?_⟩⟩
  · change W Y ∈ positive a b
    rw [harrisRealWittEvaluation_apply, hY]
    simp only [U, Pi.single_eq_same, AlgEquiv.symm_apply_apply]
    exact wittPositiveMatrix_mem_positive hab w u
  · intro i hi
    change e Y i = 0
    rw [hY]
    exact Pi.single_eq_of_ne hi _

private theorem wittEvaluation_coordinatesInverse (w : Mid → ℂ) (u : ℝ) :
    W ((coordinatesInverse D C w u).val : B) = wittPositiveMatrix a b w u := by
  change W ((e).symm (Pi.single d (wittConjugation hab (wittPositiveMatrix a b w u)))) = _
  rw [harrisRealWittEvaluation_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same,
    AlgEquiv.symm_apply_apply]

/-- The real positive Witt Lie space is the complex middle column together
with the real central direction. -/
def harrisRealWittCoordinates : 𝔫 ≃ₗ[ℝ] V := by
  refine LinearEquiv.ofBijective (coordinates D C) ⟨?_, ?_⟩
  · intro Y Z h
    have hY := wittEvaluation_eq_coordinates D C Y
    rw [h, ← wittEvaluation_eq_coordinates D C Z] at hY
    apply Subtype.ext
    apply Subtype.ext
    apply (e).injective
    funext i
    by_cases hi : i = d
    · subst i
      exact (wittConjugation hab).symm.injective hY
    · exact (((mem_harrisRealWittPositive_iff D C Y.val).mp Y.property).2 i hi).trans
        (((mem_harrisRealWittPositive_iff D C Z.val).mp Z.property).2 i hi).symm
  · rintro ⟨w, u⟩
    refine ⟨coordinatesInverse D C w u, ?_⟩
    change (fun i : Mid => W ((coordinatesInverse D C w u).val : B) i b,
      (W ((coordinatesInverse D C w u).val : B) a b).im) = (w, u)
    rw [wittEvaluation_coordinatesInverse D C]
    simp [wittPositiveMatrix_apply_middle_right, wittPositiveMatrix_apply_left_right, Complex.mul_im]

theorem harrisRealWittEvaluation_coordinates_symm (w : Mid → ℂ) (u : ℝ) :
    W (((harrisRealWittCoordinates D C).symm (w, u)).val : B) = wittPositiveMatrix a b w u := by
  let Y := (harrisRealWittCoordinates D C).symm (w, u)
  have hY : coordinates D C Y = (w, u) := (harrisRealWittCoordinates D C).apply_symm_apply _
  rw [wittEvaluation_eq_coordinates D C Y, hY]

/-- Every complex positive Witt matrix is a complex linear combination of
two real positive Witt directions. -/
theorem exists_harrisRealWittPositive_complex_pair (T : Mat) (hT : T ∈ positive a b) :
    ∃ Y Z : 𝔫, T = W (Y.val : B) + Complex.I • W (Z.val : B) := by
  let w₀ (i : Mid) := (T i b - 2 * star (T a i)) / 2
  let w₁ (i : Mid) := -Complex.I * (T i b + 2 * star (T a i)) / 2
  let e₀ := harrisRealWittCoordinates D C
  refine ⟨e₀.symm (w₀, (T a b).im), e₀.symm (w₁, -(T a b).re), ?_⟩
  rw [harrisRealWittEvaluation_coordinates_symm, harrisRealWittEvaluation_coordinates_symm]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · subst j
      simpa [wittPositiveMatrix, hab] using mem_positive.mp hT a a le_rfl
    by_cases hjb : j = b
    · subst j
      rw [wittPositiveMatrix_apply_left_right, wittPositiveMatrix_apply_left_right]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    let k : Mid := ⟨j, hja, hjb⟩
    have hrow :
        T a j = -star (w₀ k) / 2 + Complex.I * (-star (w₁ k) / 2) := by
      dsimp only [w₀, w₁, k]
      simp only [star_div₀, star_sub, star_add, star_mul, star_neg,
        show star Complex.I = -Complex.I from Complex.conj_I, star_star, star_ofNat]
      linear_combination ((star (T j b) + 2 * T a j) / 4) * Complex.I_sq
    simpa [wittPositiveMatrix, hja, hjb, k] using hrow
  by_cases hib : i = b
  · subst i
    have hz := mem_positive.mp hT b j ((weight_right hab).trans_le (neg_one_le_weight a b j))
    simpa [wittPositiveMatrix, (hab).symm] using hz
  by_cases hjb : j = b
  · subst j
    let k : Mid := ⟨i, hia, hib⟩
    have hcol : T i b = w₀ k + Complex.I * w₁ k := by
      dsimp only [w₀, w₁, k]
      linear_combination ((T i b + 2 * star (T a i)) / 2) * Complex.I_sq
    simpa [wittPositiveMatrix, hia, hib, k] using hcol
  have hz := mem_positive.mp hT i j (by
    rw [show weight a b i = 0 by simp [weight, hia, hib]]
    exact zero_le_weight hjb)
  simpa [wittPositiveMatrix, hia, hib, hjb] using hz

theorem harrisRealWittPositive_complex (Y : 𝔫) :
    ((1 : ℂ) ⊗ₜ[ℝ] Y.val) = D.harrisActualWittLie C (W (Y.val : B)) := by
  apply (D.complexLieChartEquiv C).injective
  change D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] Y.val) =
    D.complexLieChartEquiv C (D.harrisActualWittLie C (W (Y.val : B)))
  rw [D.complexLieChartEquiv_tmul C, one_smul]
  change HarrisLieAlgebra.mk (((τ).lieMultiplier D.injective_algebraMap_real Y.val : ℝ) : ℂ)
      (e (Y.val : B)) =
    (D.complexLieChartEquiv C) ((D.complexLieChartEquiv C).symm
      (harrisWittLie d r (W (Y.val : B))))
  rw [LieEquiv.apply_symm_apply, lieMultiplier_harrisRealWittPositive D C Y, Complex.ofReal_zero]
  apply HarrisLieAlgebra.ext (by rfl)
  rw [HarrisLieAlgebra.matrices_mk, harrisWittLie_matrices]
  funext i
  by_cases hi : i = d
  · subst i
    rw [Pi.single_eq_same, harrisRealWittEvaluation_apply, AlgEquiv.apply_symm_apply]
  · rw [Pi.single_eq_of_ne hi]
    exact ((mem_harrisRealWittPositive_iff D C Y.val).mp Y.property).2 i hi

theorem harrisRealWittEvaluation_unipotentExp (Y : 𝔫) :
    W (((X Y).val : G).val.1 : B) =
      1 + W (Y.val : B) + (1 / 2 : ℝ) • (W (Y.val : B)) ^ 2 := by
  change W (D.realExp C (Y.val : B)) = _
  rw [harrisRealExp_wittPositive, map_add, map_add, map_one, map_smul, map_pow]

theorem harrisRealWittEvaluation_unipotentExp_left_right (Y : 𝔫) :
    let c := harrisRealWittCoordinates D C Y
    W (((X Y).val : G).val.1 : B) a b =
      Complex.I * (c.2 : ℂ) - ((∑ i, Complex.normSq (c.1 i) : ℝ) : ℂ) / 4 := by
  rw [harrisRealWittEvaluation_unipotentExp, wittEvaluation_eq_coordinates D C Y]
  exact wittPositiveMatrix_exp_apply_left_right hab _ _

end Langlands.Shimura.KottwitzReal
