import Langlands.Algebra.ReducedNormPolynomial
import Langlands.Analysis.Local.PolynomialFiniteEvaluation
import Langlands.HarmonicAnalysis.UnitConjugation.MatrixUnitDeterminantBound

/-! # Quantitative descent of a unit in a matrix span -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open HarishChandraSchwartz Matrix MvPolynomial ReducedNorm

universe u v w z

variable {F : Type u} [NormedField F] [IsUltrametricDist F]
  {ι : Type w} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : Type z} [Fintype J]

/-- Let `F` be an infinite ultrametric normed field. For every bound on the coefficients
there is one constant that serves all ultrametric normed fields `E` with a compatible
normed `F`-algebra structure: a uniformly bounded tuple of coefficients in `E` that yields
a matrix unit of nonempty finite size with bounded inverse yields a base-field matrix
unit in the same span, and the new size is bounded by the constant times a power of the
two size bounds. -/
def MatrixUnitDescentBoundStatement (F : Type u) [NormedField F] [IsUltrametricDist F]
    [Infinite F] (ι : Type w) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (J : Type z) [Fintype J] : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (E : Type v) [NormedField E] [NormedAlgebra F E] [IsUltrametricDist E]
      (M : J → Matrix ι ι F) (x : J → E) (h : (Matrix ι ι E)ˣ) (r s : ℝ),
      (∀ j, ‖x j‖ ≤ B) → 1 ≤ r → 1 ≤ s →
      entryNorm ((h⁻¹ : (Matrix ι ι E)ˣ) : Matrix ι ι E) ≤ r →
      (∀ j, entryNorm (M j) ≤ s) →
      (h : Matrix ι ι E) = ∑ j, x j • (M j).map (algebraMap F E) →
      ∃ (y : J → F) (g : (Matrix ι ι F)ˣ),
        (g : Matrix ι ι F) = ∑ j, y j • M j ∧ glNorm g ≤ C * (s * r) ^ Fintype.card ι

theorem matrixUnitDescentBound [Infinite F] :
    MatrixUnitDescentBoundStatement.{u, v, w, z} F ι J := by
  classical
  intro B hB
  let d := Fintype.card ι
  obtain ⟨S, C₀, hC₀, hSample⟩ :=
    Langlands.Analysis.polynomialFiniteEvaluation (F := F) (ι := J) d B hB
  let T := 1 + ∑ y ∈ S, ∑ j : J, ‖y j‖
  have hTotal (y : J → F) (hy : y ∈ S) : ∑ j : J, ‖y j‖ ≤ T := by
    exact (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun j _ => norm_nonneg (a j)))
      hy).trans (le_add_of_nonneg_left zero_le_one)
  have hT : 1 ≤ T := le_add_of_nonneg_right
    (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun j _ => norm_nonneg (y j))
  let C := max T (C₀ * T ^ d)
  refine ⟨C, hT.trans (le_max_left _ _), ?_⟩
  intro E _ _ _ M x h r s hx hr hs hInv hM hRep
  let p := detPolynomial M
  have hp : p.totalDegree ≤ d := (detPolynomial_isHomogeneous M).totalDegree_le
  obtain ⟨y, hy, hEval⟩ := hSample p hp E x hx
  let g₀ : Matrix ι ι F := ∑ j, y j • M j
  have hEval₀ : eval y p = g₀.det := by
    simpa only [p, g₀, eval₂_id, RingHom.coe_id, Matrix.map_id] using
      detPolynomial_eval (RingHom.id F) M y
  rw [show eval₂ (algebraMap F E) x p = (h : Matrix ι ι E).det from
    (detPolynomial_eval (algebraMap F E) M x).trans (congrArg Matrix.det hRep.symm), hEval₀] at hEval
  have hLower : (r ^ d)⁻¹ ≤ C₀ * ‖g₀.det‖ :=
    ((matrixUnitDeterminantBound (F := E) (ι := ι) h r hr).2 hInv).trans hEval
  have hrPos : 0 < r ^ d := pow_pos (zero_lt_one.trans_le hr) _
  have hDet : 0 < ‖g₀.det‖ := by
    by_contra! hzero
    have hz : ‖g₀.det‖ = 0 := le_antisymm hzero (norm_nonneg _)
    rw [hz, mul_zero] at hLower
    exact (inv_pos.mpr hrPos).not_ge hLower
  have hu : IsUnit g₀ := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hDet))
  let g := hu.unit
  have hg : (g : Matrix ι ι F) = g₀ := hu.unit_spec
  have hSmall : entryNorm g₀ ≤ T * s := by
    apply entryNorm_le
    intro i k
    simp only [g₀, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      _ ≤ ∑ j, ‖y j * M j i k‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖y j‖ * s := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_entryNorm _ _ _).trans (hM j)) (norm_nonneg _)
      _ ≤ T * s := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hTotal y hy) (zero_le_one.trans hs)
  have hTs : 1 ≤ T * s := by
    calc
      1 ≤ T := hT
      _ ≤ T * s := le_mul_of_one_le_right (zero_le_one.trans hT) hs
  have hInvNorm : entryNorm ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) ≤ (T * s) ^ d / ‖g₀.det‖ := by
    simpa only [hg, d] using (matrixUnitDeterminantBound (F := F) (ι := ι) g (T * s) hTs).1
      (hg.symm ▸ hSmall)
  have hRecip : ‖g₀.det‖⁻¹ ≤ C₀ * r ^ d := by
    apply (inv_le_iff_one_le_mul₀ hDet).2
    have h := (inv_le_iff_one_le_mul₀ hrPos).1 hLower
    convert h using 1
    ring
  have hsr : 1 ≤ s * r := by
    exact hs.trans (le_mul_of_one_le_right (zero_le_one.trans hs) hr)
  have hsrPow : s ≤ (s * r) ^ d := by
    have hd : 1 ≤ d := Fintype.card_pos
    exact (le_mul_of_one_le_right (zero_le_one.trans hs) hr).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hsr hd)
  refine ⟨y, g, hg, max_le ?_ ?_⟩
  · exact (hg.symm ▸ hSmall).trans
      (mul_le_mul (le_max_left _ _) hsrPow (zero_le_one.trans hs)
        (zero_le_one.trans (hT.trans (le_max_left _ _))))
  · calc
      _ ≤ (T * s) ^ d / ‖g₀.det‖ := hInvNorm
      _ ≤ (T * s) ^ d * (C₀ * r ^ d) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hRecip (pow_nonneg (zero_le_one.trans hTs) _)
      _ = (C₀ * T ^ d) * (s * r) ^ d := by rw [mul_pow, mul_pow]; ring
      _ ≤ C * (s * r) ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg (zero_le_one.trans hsr) _)

section FixedExtension

variable {E : Type v} [NormedField E] [NormedAlgebra F E] [IsUltrametricDist E]

/-- A uniformly bounded tuple of extension coefficients that yields a matrix
unit with bounded inverse yields a base-field matrix unit in the same span.
The new size is bounded by a constant times a power of the two size bounds. -/
def FixedExtensionMatrixUnitDescentBoundStatement (F : Type u) [NormedField F]
    [IsUltrametricDist F] [Infinite F] (E : Type v) [NormedField E] [NormedAlgebra F E]
    [IsUltrametricDist E] (ι : Type w) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (J : Type z) [Fintype J] : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (M : J → Matrix ι ι F) (x : J → E) (h : (Matrix ι ι E)ˣ) (r s : ℝ),
      (∀ j, ‖x j‖ ≤ B) → 1 ≤ r → 1 ≤ s →
      entryNorm ((h⁻¹ : (Matrix ι ι E)ˣ) : Matrix ι ι E) ≤ r →
      (∀ j, entryNorm (M j) ≤ s) →
      (h : Matrix ι ι E) = ∑ j, x j • (M j).map (algebraMap F E) →
      ∃ (y : J → F) (g : (Matrix ι ι F)ˣ),
        (g : Matrix ι ι F) = ∑ j, y j • M j ∧ glNorm g ≤ C * (s * r) ^ Fintype.card ι

theorem fixedExtensionMatrixUnitDescentBound [Infinite F] : FixedExtensionMatrixUnitDescentBoundStatement F E ι J := by
  classical
  intro B hB
  let d := Fintype.card ι
  obtain ⟨S, C₀, hC₀, hSample⟩ :=
    Langlands.Analysis.polynomialFiniteEvaluation (F := F) (ι := J) d B hB
  let T := 1 + ∑ y ∈ S, ∑ j : J, ‖y j‖
  have hTotal (y : J → F) (hy : y ∈ S) : ∑ j : J, ‖y j‖ ≤ T := by
    exact (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun j _ => norm_nonneg (a j)))
      hy).trans (le_add_of_nonneg_left zero_le_one)
  have hT : 1 ≤ T := le_add_of_nonneg_right
    (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun j _ => norm_nonneg (y j))
  let C := max T (C₀ * T ^ d)
  refine ⟨C, hT.trans (le_max_left _ _), fun M x h r s hx hr hs hInv hM hRep => ?_⟩
  let p := detPolynomial M
  have hp : p.totalDegree ≤ d := (detPolynomial_isHomogeneous M).totalDegree_le
  obtain ⟨y, hy, hEval⟩ := hSample p hp E x hx
  let g₀ : Matrix ι ι F := ∑ j, y j • M j
  have hEval₀ : eval y p = g₀.det := by
    simpa only [p, g₀, eval₂_id, RingHom.coe_id, Matrix.map_id] using
      detPolynomial_eval (RingHom.id F) M y
  rw [show eval₂ (algebraMap F E) x p = (h : Matrix ι ι E).det from
    (detPolynomial_eval (algebraMap F E) M x).trans (congrArg Matrix.det hRep.symm), hEval₀] at hEval
  have hLower : (r ^ d)⁻¹ ≤ C₀ * ‖g₀.det‖ :=
    ((matrixUnitDeterminantBound (F := E) (ι := ι) h r hr).2 hInv).trans hEval
  have hrPos : 0 < r ^ d := pow_pos (zero_lt_one.trans_le hr) _
  have hDet : 0 < ‖g₀.det‖ := by
    by_contra! hzero
    have hz : ‖g₀.det‖ = 0 := le_antisymm hzero (norm_nonneg _)
    rw [hz, mul_zero] at hLower
    exact (inv_pos.mpr hrPos).not_ge hLower
  have hu : IsUnit g₀ := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hDet))
  let g := hu.unit
  have hg : (g : Matrix ι ι F) = g₀ := hu.unit_spec
  have hSmall : entryNorm g₀ ≤ T * s := by
    apply entryNorm_le
    intro i k
    simp only [g₀, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      _ ≤ ∑ j, ‖y j * M j i k‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖y j‖ * s := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_entryNorm _ _ _).trans (hM j)) (norm_nonneg _)
      _ ≤ T * s := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hTotal y hy) (zero_le_one.trans hs)
  have hTs : 1 ≤ T * s := by
    calc
      1 ≤ T := hT
      _ ≤ T * s := le_mul_of_one_le_right (zero_le_one.trans hT) hs
  have hInvNorm : entryNorm ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) ≤ (T * s) ^ d / ‖g₀.det‖ := by
    simpa only [hg, d] using (matrixUnitDeterminantBound (F := F) (ι := ι) g (T * s) hTs).1
      (hg.symm ▸ hSmall)
  have hRecip : ‖g₀.det‖⁻¹ ≤ C₀ * r ^ d := by
    apply (inv_le_iff_one_le_mul₀ hDet).2
    have h := (inv_le_iff_one_le_mul₀ hrPos).1 hLower
    convert h using 1
    ring
  have hsr : 1 ≤ s * r := by
    exact hs.trans (le_mul_of_one_le_right (zero_le_one.trans hs) hr)
  have hsrPow : s ≤ (s * r) ^ d := by
    have hd : 1 ≤ d := Fintype.card_pos
    exact (le_mul_of_one_le_right (zero_le_one.trans hs) hr).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hsr hd)
  refine ⟨y, g, hg, max_le ?_ ?_⟩
  · exact (hg.symm ▸ hSmall).trans
      (mul_le_mul (le_max_left _ _) hsrPow (zero_le_one.trans hs)
        (zero_le_one.trans (hT.trans (le_max_left _ _))))
  · calc
      _ ≤ (T * s) ^ d / ‖g₀.det‖ := hInvNorm
      _ ≤ (T * s) ^ d * (C₀ * r ^ d) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hRecip (pow_nonneg (zero_le_one.trans hTs) _)
      _ = (C₀ * T ^ d) * (s * r) ^ d := by rw [mul_pow, mul_pow]; ring
      _ ≤ C * (s * r) ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg (zero_le_one.trans hsr) _)

theorem fixedExtensionMatrixUnitDescentBound_explicit (F : Type u) [NormedField F]
    [IsUltrametricDist F] [Infinite F] (E : Type v) [NormedField E] [NormedAlgebra F E]
    [IsUltrametricDist E] (ι : Type w) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (J : Type z) [Fintype J] : FixedExtensionMatrixUnitDescentBoundStatement F E ι J :=
  fixedExtensionMatrixUnitDescentBound

end FixedExtension

end Langlands.HarmonicAnalysis.UnitConjugation
