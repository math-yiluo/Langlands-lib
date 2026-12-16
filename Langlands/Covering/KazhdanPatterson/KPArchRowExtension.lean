import Langlands.Covering.KazhdanPatterson.KPArchColumnIntegral

/-! # Extension by the first row and the radial weight -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix MeasureTheory
open scoped ComplexConjugate

variable {k n : ℕ}
local notation:max "Mat" r:max => Matrix (Fin r) (Fin r) ℂ
local notation:max "Uni" r:max => Matrix.unitaryGroup (Fin r) ℂ

/-- The Gram matrix of the transpose allows the first row of an upper triangular
matrix to be treated as a column without conjugating its coordinates. -/
def rowGram (T : Mat k) : Mat k := Tᵀ * Tᵀᴴ

/-- A unitary diagonalization with the specified singular squares. -/
def HasSingularSquares (T : Mat k) (x : Fin k → ℝ) : Prop :=
  ∃ U : Uni k, rowGram T = U.val * diagonal (fun i => (x i : ℂ)) * U.valᴴ

/-- Adjoin a first row and first column, preserving upper triangularity. -/
def extendRow (a : ℂ) (v : Fin k → ℂ) (T : Mat k) : Mat (k+1) :=
  Matrix.of (Fin.cons (Fin.cons a v) (fun i => Fin.cons 0 (T i)))

@[simp] theorem extendRow_zero_zero (a : ℂ) (v : Fin k → ℂ) (T : Mat k) :
    extendRow a v T 0 0 = a := by simp [extendRow]

@[simp] theorem extendRow_zero_succ (a : ℂ) (v : Fin k → ℂ) (T : Mat k) (j : Fin k) :
    extendRow a v T 0 j.succ = v j := by simp [extendRow]

@[simp] theorem extendRow_succ_zero (a : ℂ) (v : Fin k → ℂ) (T : Mat k) (i : Fin k) :
    extendRow a v T i.succ 0 = 0 := by simp [extendRow]

@[simp] theorem extendRow_succ_succ (a : ℂ) (v : Fin k → ℂ) (T : Mat k) (i j : Fin k) :
    extendRow a v T i.succ j.succ = T i j := by simp [extendRow]

private theorem extendUnitary (U : Uni k) : extendRow 1 0 U.val ∈ Matrix.unitaryGroup (Fin (k+1)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hu : U.val * U.valᴴ = 1 := U.property.2
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, one_apply, eq_comm (a := (0 : Fin (k+1)))]
  simpa [Matrix.mul_apply, one_apply] using congrFun (congrFun hu _ ) _

private theorem extendUnitary_mulVec (U : Uni k) (a : ℂ) (v : Fin k → ℂ) :
    extendRow 1 0 U.val *ᵥ Fin.cons a v = (Fin.cons a (U.val *ᵥ v) : Fin (k+1) → ℂ) := by
  ext i
  cases i using Fin.cases <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]

private theorem rowGram_extendRow {T : Mat k} {x : Fin k → ℝ} (U : Uni k)
    (h : rowGram T = U.val * diagonal (fun i => (x i : ℂ)) * U.valᴴ)
    (a : ℂ) (v : Fin k → ℂ) :
    rowGram (extendRow a (U.val *ᵥ v) T) =
      extendRow 1 0 U.val * gramUpdate (Fin.cons 0 x) (Fin.cons a v) * (extendRow 1 0 U.val)ᴴ := by
  rw [gramUpdate, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul,
    ← star_mulVec, extendUnitary_mulVec]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [rowGram, Matrix.mul_apply, Fin.sum_univ_succ, vecMulVec_apply, diagonal_apply, add_comm]
  simpa [rowGram, Matrix.mul_apply, diagonal_apply] using congrFun (congrFun h _) _

/-- Reordering the columns of the eigenvector matrix matches the sorted spectrum. -/
theorem orderedSpectrum_diagonalization {A : Mat k} (h : A.IsHermitian) :
    ∃ U : Uni k, A = U.val * diagonal (fun i => (orderedSpectrum h i : ℂ)) * U.valᴴ := by
  let e := Tuple.sort h.eigenvalues
  let U := h.eigenvectorUnitary
  have hv : U.val.submatrix id e ∈ Matrix.unitaryGroup (Fin k) ℂ := by
    have hu : U.val * U.valᴴ = 1 := U.property.2
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, hu, submatrix_id_id]
  refine ⟨⟨_, hv⟩, ?_⟩
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  have he : diagonal (fun i => (orderedSpectrum h i : ℂ)) = D.submatrix e e :=
    (submatrix_diagonal_equiv (fun i => (h.eigenvalues i : ℂ)) e).symm
  change A = U.val.submatrix id e * _ * (U.val.submatrix id e)ᴴ
  rw [he, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  exact h.spectral_theorem

theorem extendRow_hasSingularSquares {T : Mat k} {x : Fin k → ℝ} (U : Uni k)
    (h : rowGram T = U.val * diagonal (fun i => (x i : ℂ)) * U.valᴴ)
    (a : ℂ) (v : Fin k → ℂ) :
    HasSingularSquares (extendRow a (U.val *ᵥ v) T) (columnSpectrum x a v) := by
  obtain ⟨V, hV⟩ := orderedSpectrum_diagonalization
    (gramUpdate_isHermitian (Fin.cons 0 x) (Fin.cons a v))
  let W : Uni (k+1) := ⟨_, extendUnitary U⟩
  refine ⟨W * V, ?_⟩
  rw [rowGram_extendRow U h, hV]
  change W.val * (V.val * _ * V.valᴴ) * W.valᴴ = W.val * V.val * _ * (W.val * V.val)ᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem measurePreserving_unitary_mulVec (U : Uni k) :
    MeasurePreserving (fun v => U.val *ᵥ v) volume volume := by
  let L := (Matrix.toLin' U.val).restrictScalars ℝ
  have hd : L.det = 1 := by
    unfold L
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin',
      Algebra.norm_complex_apply]
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj, ← Complex.star_def, ← det_conjTranspose, ← Matrix.det_mul,
      show U.val * U.valᴴ = 1 from U.property.2, det_one, Complex.ofReal_one]
  change MeasurePreserving L volume volume
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (ne_of_eq_of_ne hd one_ne_zero), hd]
  simp

/-- Total weight of the power comparison on unscaled triangular entries. -/
def triangularWeight (n : ℕ) (x : Fin k → ℝ) : ℝ :=
  (n : ℝ) ^ (k.choose 2) * powerWeight n x

theorem columnWeight_mul_triangularWeight (hn : 0 < n) {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (u : Fin (k+1) → ℝ) :
    columnWeight n x u * triangularWeight n x = triangularWeight n u := by
  have h := powerWeight_pos hn hx
  have hc : (k+1).choose 2 = k + k.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [columnWeight, triangularWeight, triangularWeight, hc, pow_add]
  field_simp

private theorem integral_mulVec (U : Uni k) {F : (Fin k → ℂ) → ℂ} (hF : Measurable F) :
    (∫ v, F (U.val *ᵥ v)) = ∫ v, F v := by
  have h := measurePreserving_unitary_mulVec U
  exact (integral_map h.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

/-- Integration of one row preserves the comparison with the weight of the
remaining block. Only simple positive spectra are used on both sides. -/
theorem integral_extendRow_pow (hn : 0 < n) {T S : Mat k} {x : Fin k → ℝ} {a : ℂ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (ha : a ≠ 0)
    (hT : HasSingularSquares T x) (hS : HasSingularSquares S (x ^ n))
    {F G : (Fin k → ℂ) → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFG : ∀ v w : Fin k → ℂ, ∀ u : Fin (k+1) → ℝ, StrictMono u → (∀ i, 0 < u i) →
      HasSingularSquares (extendRow a v T) u →
      HasSingularSquares (extendRow (a ^ n) w S) (u ^ n) →
      F v = triangularWeight n u • G w) :
    (∫ v, F v) = triangularWeight n x • ∫ w, G w := by
  obtain ⟨U, hU⟩ := hT
  obtain ⟨V, hV⟩ := hS
  rw [← integral_mulVec U hF, ← integral_mulVec V hG, ← integral_smul]
  have h₁ := hF.comp (measurePreserving_unitary_mulVec U).measurable
  have h₂ := hG.comp (measurePreserving_unitary_mulVec V).measurable
  apply integral_columnSpectrum_pow hn hx hx0 ha h₁ (measurable_const.smul h₂)
  intro v w u hu hu0 hv hw
  have ht := extendRow_hasSingularSquares U hU a v
  have hs := extendRow_hasSingularSquares V hV (a ^ n) w
  rw [hv] at ht
  rw [hw] at hs
  change F (U.val *ᵥ v) = columnWeight n x u • triangularWeight n x • G (V.val *ᵥ w)
  rw [hFG _ _ u hu hu0 ht hs, smul_smul, columnWeight_mul_triangularWeight hn hx0]

theorem continuous_extendRow (a : ℂ) :
    Continuous (fun p : (Mat k) × (Fin k → ℂ) => extendRow a p.2 p.1) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [extendRow_zero_zero,
    extendRow_zero_succ, extendRow_succ_zero, extendRow_succ_succ] <;> fun_prop

/-- Iterate the integrations over the unscaled entries above the diagonal,
starting with the first row. -/
def rowIntegral : {r : ℕ} → (Fin r → ℂ) → (Mat r → ℂ) → ℂ
  | 0, _, F => F 0
  | _k+1, a, F => rowIntegral (Fin.tail a) (fun T => ∫ v, F (extendRow (a 0) v T))

private theorem measurable_integral_extendRow (a : ℂ) {F : Mat k.succ → ℂ}
    (hF : Measurable F) : Measurable (fun T : Mat k => ∫ v, F (extendRow a v T)) := by
  have h := hF.comp (continuous_extendRow (k := k) a).measurable
  exact (StronglyMeasurable.integral_prod_right
    (f := fun T v => F (extendRow a v T)) h.stronglyMeasurable).measurable

/-- Arbitrary rank comparison of iterated triangular integrals. It suffices to
match on simple positive singular squares. -/
theorem rowIntegral_pow (hn : 0 < n) {a : Fin k → ℂ} (ha : ∀ i, a i ≠ 0)
    {F G : Mat k → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFG : ∀ T S : Mat k, ∀ x : Fin k → ℝ, StrictMono x → (∀ i, 0 < x i) →
      HasSingularSquares T x → HasSingularSquares S (x ^ n) →
      F T = triangularWeight n x • G S) :
    rowIntegral a F = rowIntegral (a ^ n) G := by
  induction k with
  | zero =>
    have h (T : Mat 0) (x : Fin 0 → ℝ) : HasSingularSquares T x :=
      ⟨1, Subsingleton.elim _ _⟩
    have he := hFG 0 0 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (h _ _) (h _ _)
    simpa [rowIntegral, triangularWeight, powerWeight] using he
  | succ k ih =>
    rw [rowIntegral, rowIntegral, show Fin.tail (a ^ n) = Fin.tail a ^ n from rfl]
    apply ih (fun i => ha i.succ) (measurable_integral_extendRow _ hF)
      (measurable_integral_extendRow _ hG)
    intro T S x hm hx hT hS
    have hc (b : ℂ) (A : Mat k) : Continuous (fun v => extendRow b v A) :=
      (continuous_extendRow b).comp (continuous_const.prodMk continuous_id)
    apply integral_extendRow_pow hn hm.injective hx (ha 0) hT hS
      (hF.comp (hc _ T).measurable) (hG.comp (hc _ S).measurable)
    exact fun v w u => hFG _ _ u

end Langlands.KazhdanPatterson.KPArchRadial
