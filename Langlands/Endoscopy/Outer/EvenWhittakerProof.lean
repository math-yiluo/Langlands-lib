import Langlands.Endoscopy.Outer.EvenWhittakerStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalSource
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof

/-! # The standard Whittaker character in rational and split coordinates -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

open GroupScheme.OrthogonalMatrix _root_.Matrix
open scoped _root_.Matrix

namespace WhittakerComparison

variable {m : ℕ} {F K : Type*} [Field F] [Field K] {d : Fˣ} {r : K}

/-! ## The grade filtration -/

private theorem position_injective (m : ℕ) : Function.Injective (position m) := by
  rintro ((_ | i) | (_ | i)) ((_ | j) | (_ | j)) <;> simp [position, Fin.ext_iff] <;> omega

private theorem grade_le (i j : Index m) :
    grade m j ≤ grade m i ↔ position m j ≤ position m i ∨ i = .inl none ∧ j = .inr none := by
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [grade, position] <;> omega

private theorem unitriangular {A : Matrix (Index m) (Index m) K}
    (h : ∀ i j, grade m j ≤ grade m i → (A - 1) i j = 0) :
    A.BlockTriangular (position m) ∧ ∀ i, A i i = 1 := by
  constructor
  · intro i j hij
    have hne : i ≠ j := fun he => hij.ne (congrArg (position m) he.symm)
    simpa only [Matrix.sub_apply, one_apply_ne hne, sub_zero] using
      h i j ((grade_le i j).mpr (.inl hij.le))
  · intro i
    simpa only [Matrix.sub_apply, one_apply_eq, sub_eq_zero] using h i i le_rfl

/-- Multiplying a strictly lowering map on either side by filtration-preserving maps. -/
private theorem lower_product {A B D : Matrix (Index m) (Index m) K}
    (hB : B.BlockTriangular (grade m)) (hD : D.BlockTriangular (grade m))
    (hA : ∀ i j, grade m j ≤ grade m i → A i j = 0) :
    ∀ i j, grade m j ≤ grade m i → (B * A * D) i j = 0 := by
  intro i j hij
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge (grade m j) (grade m k) with hk | hk
  · rw [hD hk, mul_zero]
  apply mul_eq_zero_of_left
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rcases lt_or_ge (grade m l) (grade m i) with hl | hl
  · rw [hB hl, zero_mul]
  · rw [hA l k (hk.trans (hij.trans hl)), mul_zero]

private theorem matrix_product (g h : full m d) : matrix (g * h) = matrix g * matrix h :=
  LinearMap.toMatrix'_comp _ _

/-- The determinant and inverse conditions follow from strict lowering for `g - 1`. -/
private theorem mem_iff (g : full m d) : g ∈ unipotent m d ↔ Lowers g := by
  refine ⟨fun hg => hg.2.1, fun hg => ?_⟩
  obtain ⟨ht, hd⟩ := unitriangular (A := matrix g) hg
  have hdet : (matrix g).det = 1 := by
    let ord := LinearOrder.lift' (position m) (position_injective m)
    rw [det_of_isUpperTriangular (M := matrix g) (by exact ht)]
    exact Finset.prod_eq_one fun i _ => hd i
  refine ⟨(mem_special_iff g).mpr hdet, hg, ?_⟩
  have hi : matrix g⁻¹ * matrix g = 1 := by
    rw [← matrix_product, inv_mul_cancel]
    exact LinearMap.toMatrix'_id
  have hu : IsUnit (matrix g) := (isUnit_iff_isUnit_det _).mpr (hdet.symm ▸ isUnit_one)
  let : Invertible (matrix g) := hu.invertible
  have ht' : (matrix g⁻¹).BlockTriangular (grade m) := by
    rw [← inv_eq_left_inv hi]
    apply blockTriangular_inv_of_blockTriangular
    intro i j hij
    have hne : i ≠ j := fun he => hij.ne (congrArg (grade m) he.symm)
    simpa only [Matrix.sub_apply, one_apply_ne hne, sub_zero] using hg i j hij.le
  intro i j hij
  have h := lower_product ht' blockTriangular_one hg i j hij
  rw [Matrix.mul_one, mul_sub, hi, Matrix.mul_one, Matrix.sub_apply, sub_eq_zero] at h
  rw [Matrix.sub_apply, sub_eq_zero]
  exact h.symm

/-! ## The rational reflection -/

private theorem reflection (m : ℕ) (d : Fˣ) :
    matrix (epsilon m d) = Matrix.diagonal
      (fun i : Index m => if i = .inr none then (-1 : F) else 1) := by
  ext i j
  rw [matrix, LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
  change reflect m F (Pi.single j 1) i = _
  by_cases hij : i = j <;> simp [reflect, hij]

private theorem preserves (m : ℕ) (d : Fˣ) (ψ : AddChar F ℂ) :
    Outer.Preserves (epsilon m d) (unipotent m d) (whittaker m d ψ) := by
  intro u
  let e := epsilon m d
  have he : e * e = 1 := (sq e).symm.trans (epsilon_sq m d)
  have ht : (matrix e).BlockTriangular (grade m) := by
    rw [reflection]
    exact blockTriangular_diagonal _
  have hv : e * u.val * e ∈ unipotent m d := by
    apply (mem_iff _).mpr
    have h := lower_product ht ht u.property.2.1
    have h1 : matrix (1 : full m d) = 1 := LinearMap.toMatrix'_id
    rw [mul_sub, Matrix.mul_one, sub_mul, ← matrix_product, ← matrix_product,
      ← matrix_product, he, h1] at h
    exact h
  refine ⟨⟨_, hv⟩, ?_, ?_⟩
  · change e * u.val = e * u.val * e * e
    rw [mul_assoc, he, mul_one]
  · apply Units.ext
    change ψ (whittakerSum (e * u.val * e)) = ψ (whittakerSum u.val)
    congr 1
    unfold whittakerSum
    apply Finset.sum_congr rfl
    intro i _
    rw [matrix_product, matrix_product, reflection, mul_diagonal, diagonal_mul]
    have hc : rightColumn i ≠ .inr none := by
      unfold rightColumn
      split <;> simp
    simp [leftRow, hc]

/-! ## Scalar extension and the middle plane -/

private theorem change_triangular (m : ℕ) (r : K) :
    (changeBasis m r).BlockTriangular (grade m) := by
  intro i j hij
  have hne : i ≠ j := fun he => hij.ne (congrArg (grade m) he.symm)
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [grade, changeBasis, hne] at hij ⊢

private theorem lower_iff [Algebra F K] (hc : IsUnit (changeBasis m r)) (g : full m d) :
    Lowers g ↔ ∀ i j, grade m j ≤ grade m i → (sourceMatrix r g - 1) i j = 0 := by
  let C := changeBasis m r
  let B := (matrix g - 1).map (algebraMap F K)
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det _).mp hc
  have ht : C.BlockTriangular (grade m) := change_triangular m r
  let : Invertible C := hc.invertible
  have hi := blockTriangular_inv_of_blockTriangular ht
  have h : sourceMatrix r g - 1 = C * B * C⁻¹ := by
    unfold B
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      mul_sub, Matrix.mul_one, sub_mul, mul_nonsing_inv C hdet]
    rfl
  have hb (i j : Index m) : B i j = 0 ↔ (matrix g - 1) i j = 0 :=
    map_eq_zero_iff _ (algebraMap F K).injective
  rw [h]
  constructor
  · intro hg
    exact lower_product ht hi fun i j hij => (hb i j).mpr (hg i j hij)
  · intro ha i j hij
    have hh := lower_product hi ht ha i j hij
    rw [Matrix.mul_assoc C⁻¹, nonsing_inv_mul_cancel_right C _ hdet,
      nonsing_inv_mul_cancel_left C _ hdet] at hh
    exact (hb i j).mp hh

/-- Isotropy of the second middle column forces the upper middle entry to vanish. -/
private theorem middle_zero [CharZero K] {A : Matrix (Index m) (Index m) K}
    (ha : Aᵀ * polarMatrix (Half m) K * A = polarMatrix (Half m) K)
    (ht : A.BlockTriangular (position m)) (hd : ∀ i, A i i = 1) :
    A (.inl none) (.inr none) = 0 := by
  have hj (i j : Index m) : (polarMatrix (Half m) K * A) i j = A i.swap j := by
    cases i <;> simp [mul_apply, Fintype.sum_sum_type, polarMatrix, one_apply, ite_mul]
  have hz (i : Fin m) : A (.inr (some i)) (.inr none) = 0 := by
    apply ht
    simp only [position]
    omega
  rw [Matrix.mul_assoc] at ha
  have h := congrArg (fun M : Matrix (Index m) (Index m) K => M (.inr none) (.inr none)) ha
  rw [mul_apply] at h
  simp only [transpose_apply, hj, Fintype.sum_sum_type, Fintype.sum_option,
    Sum.swap_inl, Sum.swap_inr, hd, hz] at h
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  rw [mul_zero, two_mul]
  simpa [polarMatrix] using h

private theorem split_iff [CharZero K] {A : Matrix (Index m) (Index m) K}
    (ha : Aᵀ * polarMatrix (Half m) K * A = polarMatrix (Half m) K) :
    (∀ i j, grade m j ≤ grade m i → (A - 1) i j = 0) ↔
      A.BlockTriangular (position m) ∧ ∀ i, A i i = 1 := by
  refine ⟨unitriangular, ?_⟩
  rintro ⟨ht, hd⟩ i j hij
  rw [Matrix.sub_apply, sub_eq_zero]
  rcases (grade_le i j).mp hij with h | ⟨rfl, rfl⟩
  · rcases h.lt_or_eq with hlt | heq
    · have hne : j ≠ i := fun he => hlt.ne (congrArg (position m) he)
      rw [ht hlt, one_apply_ne' hne]
    · rw [position_injective m heq, hd, one_apply_eq]
  · rw [middle_zero ha ht hd, one_apply_ne (by simp)]

/-! ## The two final simple roots -/

private theorem compare_sum [Algebra F K] (hc : IsUnit (changeBasis m r)) (g : full m d) :
    algebraMap F K (whittakerSum g) = splitSum (sourceMatrix r g) := by
  have h : sourceMatrix r g * changeBasis m r =
      changeBasis m r * (matrix g).map (algebraMap F K) :=
    nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hc)
  rw [whittakerSum, map_sum, splitSum]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg (fun M : Matrix (Index m) (Index m) K => M (leftRow i) (rightColumn i)) h.symm
  by_cases hi : i.val + 1 < m
  · have hn : i.val + 1 ≠ m := hi.ne
    simpa [rightColumn, leftRow, hi, hn, mul_apply, Fintype.sum_sum_type, Fintype.sum_option,
      changeBasis, mul_ite, ite_mul] using he
  · have heq : i.val + 1 = m := by omega
    simpa [rightColumn, leftRow, hi, heq, mul_apply, Fintype.sum_sum_type, Fintype.sum_option,
      changeBasis, mul_ite, ite_mul] using he

end WhittakerComparison
open WhittakerComparison

/-- The rational Whittaker datum is fixed by ε and agrees with the standard split formulas. -/
theorem evenWhittaker : EvenWhittakerStatement := by
  intro F _ _ m d ψ
  refine ⟨preserves m d ψ, fun _ => rfl, ?_⟩
  intro K _ _ _ r hr g
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hc, _, _, _, _, _, _, himage⟩ := sourceStatement F m d K r hr
  have ha := ((himage (sourceMatrix r g)).mp ⟨g, rfl⟩).1
  exact ⟨(mem_iff g).trans ((lower_iff hc g).trans (split_iff ha)), compare_sum hc g⟩

end Langlands.Endoscopy.EvenOrthogonal
