import Langlands.Endoscopy.Outer.WhittakerTraceStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalStatement
import Mathlib.Algebra.Group.AddChar

/-! # Whittaker data of the standard pinned even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

universe u v

variable {m : ℕ} {F : Type u} [Field F] {d : Fˣ}

/-- The two middle coordinates belong to a single graded piece. -/
def grade (m : ℕ) : Index m → ℕ
  | .inl (some i) => i.val
  | .inl none | .inr none => m
  | .inr (some i) => 2 * m - i.val

/-- The matrix minus the identity strictly lowers the filtration. -/
def Lowers (g : full m d) : Prop := ∀ i j, grade m j ≤ grade m i → (matrix g - 1) i j = 0

private theorem nearDiagonal {g h : full m d} (hg : Lowers g) (hh : Lowers h)
    (i j : Index m) (hij : grade m j ≤ grade m i + 1) :
    (matrix (g * h) - 1) i j = (matrix g - 1) i j + (matrix h - 1) i j := by
  have hm : matrix (g * h) = matrix g * matrix h := LinearMap.toMatrix'_comp _ _
  have hz : ((matrix g - 1) * (matrix h - 1)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : grade m k ≤ grade m i
    · rw [hg i k hki, zero_mul]
    · rw [hh k j (by omega), mul_zero]
  rw [hm, show matrix g * matrix h - 1 =
      (matrix g - 1) * (matrix h - 1) + ((matrix g - 1) + (matrix h - 1)) by
    rw [sub_mul, mul_sub, one_mul, mul_one]; abel]
  rw [Matrix.add_apply, hz, zero_add, Matrix.add_apply]

private theorem lowers_mul {g h : full m d} (hg : Lowers g) (hh : Lowers h) : Lowers (g * h) := by
  intro i j hji
  rw [nearDiagonal hg hh i j (by omega), hg i j hji, hh i j hji, zero_add]

private theorem matrix_one (m : ℕ) (d : Fˣ) : matrix (1 : full m d) = 1 :=
  LinearMap.toMatrix'_id

/-- The upper unipotent radical in rational coordinates, as a subgroup of O. -/
def unipotent (m : ℕ) (d : Fˣ) : Subgroup (full m d) where
  carrier := {g | g ∈ special m d ∧ Lowers g ∧ Lowers g⁻¹}
  one_mem' := by
    have h : Lowers (1 : full m d) := by intro i j _; rw [matrix_one, sub_self]; rfl
    exact ⟨(special m d).one_mem, h, by rwa [inv_one]⟩
  mul_mem' := by
    rintro g h ⟨gs, gl, gi⟩ ⟨hs, hl, hi⟩
    exact ⟨(special m d).mul_mem gs hs, lowers_mul gl hl, by rw [mul_inv_rev]; exact lowers_mul hi gi⟩
  inv_mem' := by
    rintro g ⟨gs, gl, gi⟩
    exact ⟨(special m d).inv_mem gs, gi, by rwa [inv_inv]⟩

def leftRow (i : Fin m) : Index m := .inl (some i)

def rightColumn (i : Fin m) : Index m :=
  if h : i.val + 1 < m then .inl (some ⟨i.val + 1, h⟩) else .inl none

/-- Includes both end roots through the trace coordinate of the middle plane. -/
def whittakerSum (g : full m d) : F := ∑ i : Fin m, matrix g (leftRow i) (rightColumn i)

private theorem offDiagonal (i : Fin m) : (1 : Matrix (Index m) (Index m) F)
    (leftRow i) (rightColumn i) = 0 := by
  rw [Matrix.one_apply, ite_eq_right]
  unfold leftRow rightColumn
  split <;> simp [Fin.ext_iff]

private def coordinateSum (m : ℕ) (d : Fˣ) : unipotent m d →* Multiplicative F where
  toFun g := Multiplicative.ofAdd (whittakerSum g.val)
  map_one' := by
    change Multiplicative.ofAdd (whittakerSum (1 : full m d)) = 1
    simp [whittakerSum, matrix_one, offDiagonal]
  map_mul' g h := by
    change Multiplicative.ofAdd (whittakerSum (g.val * h.val)) =
      Multiplicative.ofAdd (whittakerSum g.val + whittakerSum h.val)
    congr 1
    rw [whittakerSum, whittakerSum, whittakerSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : grade m (rightColumn i) ≤ grade m (leftRow i) + 1 := by
      unfold rightColumn leftRow
      split <;> simp only [grade] <;> omega
    simpa only [Matrix.sub_apply, offDiagonal, sub_zero] using
      nearDiagonal g.property.2.1 h.property.2.1 _ _ hi

def whittaker (m : ℕ) (d : Fˣ) (ψ : AddChar F ℂ) : unipotent m d →* ℂˣ :=
  ψ.toMonoidHom.toHomUnits.comp (coordinateSum m d)

/-- Sum of the simple-root coordinates in the split matrix model of §A.3. -/
def splitSum {K : Type v} [Field K] (A : Matrix (Index m) (Index m) K) : K :=
  ∑ i : Fin m, (A (leftRow i) (rightColumn i) +
    if i.val + 1 = m then A (leftRow i) (.inr none) else 0)

/-- Comparison with the split matrices and invariance under the outer reflection. -/
def EvenWhittakerStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (ψ : AddChar F ℂ),
    Outer.Preserves (epsilon m d) (unipotent m d) (whittaker m d ψ) ∧
    (∀ g : unipotent m d, (whittaker m d ψ g : ℂ) = ψ (whittakerSum g.val)) ∧
    ∀ (K : Type v) [Field K] [Algebra F K] [IsGalois F K] (r : K),
      r ^ 2 = algebraMap F K d.val → ∀ g : full m d,
        (g ∈ unipotent m d ↔ (sourceMatrix r g).BlockTriangular (position m) ∧
          ∀ i, sourceMatrix r g i i = 1) ∧
        algebraMap F K (whittakerSum g) = splitSum (sourceMatrix r g)

end Langlands.Endoscopy.EvenOrthogonal
