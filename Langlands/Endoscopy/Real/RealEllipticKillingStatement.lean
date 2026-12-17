import Langlands.Endoscopy.Real.RealEllipticVectorStatement
import Mathlib.Algebra.Lie.TraceForm

/-! # The Killing form on the split even orthogonal Lie algebra -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticDenominator EllipticDiscriminant EllipticFiltration
  EllipticSpin EllipticWord
attribute [local instance 100] LieRing.ofAssociativeRing

namespace EllipticKilling

variable {m : ℕ}

theorem product_entry (X Y : Operators m) (i j : Index m) :
    entry (X * Y) i j = ∑ k, entry X i k * entry Y k j := by
  change LinearMap.toMatrix' (X * Y) i j = _
  rw [LinearMap.toMatrix'_mul, Matrix.mul_apply]
  rfl

theorem reverse_product {X Y : Operators m} (hx : X ∈ skew m) (hy : Y ∈ skew m)
    (i j : Index m) : entry (X * Y) i j = entry (Y * X) j.swap i.swap := by
  rw [product_entry, product_entry]
  refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun k => ?_
  change entry X i k * entry Y k j = entry Y j.swap k.swap * entry X k.swap i.swap
  rw [hx i k, hy k j, neg_mul_neg, mul_comm]

/-- Skew endomorphisms for the paired axes, with the commutator bracket. -/
def algebra (m : ℕ) : LieSubalgebra ℂ (Operators m) where
  toSubmodule := skew m
  lie_mem' := by
    intro X Y hx hy i j
    change entry (X * Y) i j - entry (Y * X) i j =
      -(entry (X * Y) j.swap i.swap - entry (Y * X) j.swap i.swap)
    rw [reverse_product hx hy i j, reverse_product hy hx i j, neg_sub]

def matrix (X : algebra m) : Mat m := LinearMap.toMatrix' X.val

theorem skew_entry (X : algebra m) (i j : Index m) :
    matrix X i j = -matrix X j.swap i.swap := X.property i j

/-- Put a skew matrix into the Lie algebra without changing the signed axes. -/
def ofMatrix (M : Mat m) (h : ∀ i j, M i j = -M j.swap i.swap) : algebra m := by
  refine ⟨Matrix.toLin' M, fun i j => ?_⟩
  change LinearMap.toMatrix' (Matrix.toLin' M) i j = -LinearMap.toMatrix' (Matrix.toLin' M) _ _
  rw [LinearMap.toMatrix'_toLin']
  exact h i j

@[simp] theorem matrix_ofMatrix (M : Mat m) (h) : matrix (ofMatrix M h) = M :=
  LinearMap.toMatrix'_toLin' M

end EllipticKilling

open EllipticKilling

/-- The adjoint trace in dimension `2 * (m + 1)` in terms of the vector trace. -/
def RealEllipticKillingStatement : Prop :=
  ∀ (m : ℕ) (X Y : algebra m), killingForm ℂ (algebra m) X Y =
    (2 * (m : ℂ)) * (matrix X * matrix Y).trace


namespace EllipticKilling

variable {m : ℕ}

/-- The matrix unit with its skew partner. -/
def paired (i j : Index m) : algebra m :=
  ofMatrix (Matrix.single i j 1 - Matrix.single j.swap i.swap 1) (by
    intro r s
    simp only [Matrix.sub_apply, Matrix.single_apply, neg_sub]
    rcases i with i | i <;> rcases j with j | j <;> rcases r with r | r <;>
      rcases s with s | s <;> simp [and_comm])

theorem unit_pairing (h : RealEllipticKillingStatement) (i j : Index m) (Y : algebra m) :
    killingForm ℂ (algebra m) (paired i j) Y = 4 * (m : ℂ) * matrix Y j i := by
  rw [h, paired, matrix_ofMatrix, sub_mul, Matrix.trace_sub, Matrix.trace_single_mul,
    Matrix.trace_single_mul, one_smul, one_smul, ← neg_eq_iff_eq_neg.mpr (skew_entry Y j i)]
  ring

def signs (x : Half m → ℂ) : Index m → ℂ := Sum.elim x (-x)

def cartan (x : Half m → ℂ) : algebra m :=
  ofMatrix (Matrix.diagonal (signs x)) (by
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> simp [signs, Matrix.diagonal_apply, eq_comm] <;> split <;> simp_all)

theorem cartan_pairing (h : RealEllipticKillingStatement) (x y : Half m → ℂ) :
    killingForm ℂ (algebra m) (cartan x) (cartan y) = 4 * (m : ℂ) * ∑ i, x i * y i := by
  rw [h, cartan, cartan, matrix_ofMatrix, matrix_ofMatrix, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fintype.sum_sum_type]
  simp only [signs, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul_neg]
  ring

def walls (m : ℕ) : Finset (Upper m) :=
  Finset.univ.filter fun a => EllipticWord.height m (coroot a) = 1

@[simp] theorem mem_walls (a : Upper m) :
    a ∈ walls m ↔ EllipticWord.height m (coroot a) = 1 := by simp [walls]

/-- The sum of the positive simple coordinates for the matrix pinning. -/
def functional (Y : algebra m) : ℂ := ∑ a ∈ walls m, matrix Y (col a) (row a)

def Dual (X : algebra m) : Prop :=
  ∀ Y, killingForm ℂ (algebra m) X Y = functional Y

/-- The negative simple sum in the Killing normalization. -/
def nilpotent (m : ℕ) : algebra m :=
  (4 * (m : ℂ))⁻¹ • ∑ a ∈ walls m, paired (row a) (col a)

variable [NeZero m]

theorem four_ne : 4 * (m : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne m))

theorem dual_nilpotent (h : RealEllipticKillingStatement) : Dual (nilpotent m) := by
  intro Y
  rw [nilpotent, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  simp only [unit_pairing h, smul_eq_mul, ← Finset.mul_sum, functional]
  rw [inv_mul_cancel_left₀ four_ne]

theorem Dual.probe {X : algebra m} (hx : Dual X) (h : RealEllipticKillingStatement)
    (i j : Index m) : matrix X i j = (4 * (m : ℂ))⁻¹ * functional (paired j i) := by
  rw [← hx, show killingForm ℂ (algebra m) X (paired j i) =
    killingForm ℂ (algebra m) (paired j i) X by rw [h, h, Matrix.trace_mul_comm],
    unit_pairing h, inv_mul_cancel_left₀ four_ne]

omit [NeZero m] in
theorem root_ext {a b : Upper m} (hr : row a = row b) (hc : col a = col b) : a = b := by
  rcases a with ⟨p | i,s⟩ <;> rcases b with ⟨q | j,t⟩ <;> cases s <;> cases t <;>
    simp [row, col, first, second] at * <;> grind [Prod.ext, Subtype.ext]

omit [NeZero m] in
theorem col_positive (a : Upper m) : 0 < grade (col a) := by
  simp only [EllipticFiltration.grade, col, level]
  omega

theorem Dual.simple {X : algebra m} (hx : Dual X) (h : RealEllipticKillingStatement)
    {a : Upper m} (ha : EllipticWord.height m (coroot a) = 1) :
    matrix X (row a) (col a) = (4 * (m : ℂ))⁻¹ := by
  have hg := gap a
  have hc := col_positive a
  have hn (b : Upper m) : (row a).swap ≠ col b := by
    have := col_positive b
    have := grade_swap (row a)
    intro he
    rw [he] at this
    omega
  rw [hx.probe h, functional, Finset.sum_eq_single_of_mem a ((mem_walls a).mpr ha)]
  · simp [paired, hn]
  intro b _ hne
  have hn' : ¬ (col a = col b ∧ row a = row b) := fun e => hne (root_ext e.2 e.1).symm
  simp [paired, hn, hn']

theorem Dual.bounded {X : algebra m} (hx : Dual X) (h : RealEllipticKillingStatement) :
    AtLeast grade (-1) (matrix X) := by
  intro i j hij
  rw [hx.probe h, functional, Finset.sum_eq_zero, mul_zero]
  intro b hb
  have hg := (gap b).trans ((mem_walls b).mp hb)
  have h₁ : ¬(j = col b ∧ i = row b) := by rintro ⟨rfl,rfl⟩; omega
  have h₂ : ¬(i.swap = col b ∧ j.swap = row b) := by
    rintro ⟨hi,hj⟩
    rw [← hi, ← hj, grade_swap, grade_swap] at hg
    omega
  simp [paired, h₁, h₂]

/-- Frequencies of the toral element dual to a weight ending in zero. -/
def scaled (w : Fin m → ℝ) (i : Fin m) : ℝ := w i / (4 * m)

def rescale (m : ℕ) [NeZero m] (_ : Upper m) : ℂˣ := Units.mk0 _ (four_ne (m := m))

theorem four_pos : 0 < 4 * (m : ℝ) :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m)))

/-- Killing duality on the diagonal Cartan, with the differential specified on all axes. -/
structure CartanDual (w : Fin m → ℝ) (H : algebra m) : Prop where
  diagonal : ∀ i j, i ≠ j → matrix H i j = 0
  dual (x : Half m → ℂ) : killingForm ℂ (algebra m) H (cartan x) =
    ∑ i, (extend w i : ℂ) * x i

variable {w : Fin m → ℝ} {H X Z : algebra m}

omit [NeZero m] in
theorem scaled_eq (w : Fin m → ℝ) (i : Half m) :
    (extend (scaled w) i : ℂ) = (4 * (m : ℂ))⁻¹ * (extend w i : ℂ) := by
  cases i <;> simp [extend, scaled, div_eq_inv_mul]

theorem cartan_dual (h : RealEllipticKillingStatement) (w : Fin m → ℝ) :
    CartanDual w (cartan fun i => (extend (scaled w) i : ℂ)) := by
  constructor
  · intro i j hij
    rw [cartan, matrix_ofMatrix, Matrix.diagonal_apply_ne _ hij]
  intro x
  rw [cartan_pairing h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaled_eq, mul_assoc (4 * (m : ℂ))⁻¹, mul_inv_cancel_left₀ four_ne]

theorem CartanDual.initial (hc : CartanDual w H) (h : RealEllipticKillingStatement) :
    matrix (-Complex.I • H) = Matrix.diagonal (EllipticAxes.frequency (scaled w)) := by
  let x := fun i : Half m => matrix H (.inl i) (.inl i)
  have he : H = cartan x := by
    apply Subtype.ext
    apply LinearMap.toMatrix'.injective
    change matrix H = matrix (cartan x)
    rw [cartan, matrix_ofMatrix]
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      cases i with
      | inl i => rfl
      | inr i => exact skew_entry H (.inr i) (.inr i)
    rw [hc.diagonal i j hij, Matrix.diagonal_apply_ne _ hij]
  have hx (i) : x i = (extend (scaled w) i : ℂ) := by
    have e := hc.dual (Pi.single i 1)
    rw [he, cartan_pairing h] at e
    simp [Pi.single_apply] at e
    rw [scaled_eq, ← e, inv_mul_cancel_left₀ four_ne]
  rw [he, show matrix (-Complex.I • cartan x) = -Complex.I • matrix (cartan x) from
    map_smul LinearMap.toMatrix' _ (cartan x).val, cartan, matrix_ofMatrix]
  ext i j
  by_cases hij : i = j
  · subst j
    cases i <;> simp [signs, EllipticAxes.frequency, hx, mul_comm]
  simp [Matrix.diagonal_apply_ne _ hij]

/-- The two Killing duals give the toral and section entries for the splitting argument.
The section displacement need only have nonnegative grade. -/
theorem sectionData (h : RealEllipticKillingStatement) (ha : StrictAnti w)
    (hp : ∀ i, 0 < w i) (hc : CartanDual w H) (hx : Dual X)
    (hz : AtLeast grade 0 (matrix Z - matrix X)) (τ F : algebra m → algebra m)
    (hr : τ Z = Z) (hf : F Z = Z) :
    EllipticVector.SectionData matrix τ F (-Complex.I • H) Z (scaled w) (rescale m) where
  decreasing := fun _ _ he => div_lt_div_of_pos_right (ha he) four_pos
  positive i := div_pos (hp i) four_pos
  initial := hc.initial h
  real := hr
  fixed := hf
  bounded := by
    intro i j hij
    exact (sub_eq_zero.mp (hz i j (by omega))).trans (hx.bounded h i j hij)
  simple := by
    intro a ha
    have hg := (gap a).trans ha
    exact (sub_eq_zero.mp (hz _ _ (by omega))).trans (hx.simple h ha)
  invariant := fun _ _ => rfl
  scale := fun _ _ => ⟨4 * (m : ℝ), four_pos, by simp [rescale]⟩

end EllipticKilling

end Langlands.Endoscopy.Real
