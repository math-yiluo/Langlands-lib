import Langlands.Endoscopy.Real.RealEllipticKillingStatement
import Mathlib.Algebra.Lie.Sl2

/-! # Principal triples and the filtration of the type D Kostant section -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticFiltration EllipticKilling EllipticWord

attribute [local instance 100] LieRing.ofAssociativeRing

namespace EllipticTriple

variable {m : ℕ}

/-- The diagonal grading element, with the simple roots of weight two. -/
def grading (m : ℕ) : algebra m := cartan fun i => 2 * (level i : ℂ)

/-- Symmetry for both the diagram and the quasi-split real form. -/
structure Fixed (X : algebra m) : Prop where
  real (i j) : star (matrix X i j) = matrix X i j
  diagram (i j) : matrix X (EllipticKernel.flip m i) (EllipticKernel.flip m j) = matrix X i j

/-- The lowering element is the normalized negative simple sum. -/
structure Principal (E : algebra m) : Prop where
  triple : IsSl2Triple (grading m) E (nilpotent m)
  raising : Fixed E
  lowering : Fixed (nilpotent m)

end EllipticTriple

open EllipticTriple

/-- A compatible principal triple in every positive value of the ordinary plane count. -/
def RealEllipticTripleStatement : Prop :=
  ∀ (m : ℕ) [NeZero m], ∃ E : algebra m, Principal E

namespace EllipticTriple

variable {m : ℕ} {E Z : algebra m}

theorem matrix_injective : Function.Injective (matrix (m := m)) :=
  fun _ _ h => Subtype.ext (LinearMap.toMatrix'.injective h)

theorem matrix_lie (X Y : algebra m) :
    matrix ⁅X,Y⁆ = matrix X * matrix Y - matrix Y * matrix X := by
  change LinearMap.toMatrix' (X.val * Y.val - Y.val * X.val) = _
  rw [map_sub, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
  rfl

theorem matrix_grading (m : ℕ) :
    matrix (grading m) = Matrix.diagonal (fun i => 2 * (grade i : ℂ)) := by
  rw [grading, cartan, matrix_ofMatrix]
  congr 1
  funext i
  cases i <;> simp [signs, EllipticFiltration.grade]

theorem bracket (X : algebra m) (i j : Index m) : matrix ⁅grading m, X⁆ i j =
    (2 * ((grade i - grade j : ℤ) : ℂ)) * matrix X i j := by
  rw [matrix_lie, matrix_grading, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Int.cast_sub]
  ring

/-- Extract the component of degree `d` in the matrix grading. -/
def part (d : ℤ) (X : algebra m) : algebra m :=
  ofMatrix (Matrix.of fun i j => if grade i - grade j = d then matrix X i j else 0) (by
    intro i j
    simp only [Matrix.of_apply, grade_swap, neg_sub_neg]
    split
    · exact skew_entry X i j
    simp)

@[simp] theorem matrix_part (d : ℤ) (X : algebra m) (i j : Index m) :
    matrix (part d X) i j = if grade i - grade j = d then matrix X i j else 0 := by
  rw [part, matrix_ofMatrix, Matrix.of_apply]

theorem weight (d : ℤ) (X : algebra m) : ⁅grading m, part d X⁆ = (2 * (d : ℂ)) • part d X := by
  apply matrix_injective
  ext i j
  rw [bracket, show matrix ((2 * (d : ℂ)) • part d X) = (2 * (d : ℂ)) • matrix (part d X) from
    map_smul LinearMap.toMatrix' _ (part d X).val, Matrix.smul_apply, smul_eq_mul, matrix_part]
  split <;> simp_all

theorem Principal.support (p : Principal E) {i j : Index m} (he : matrix E i j ≠ 0) :
    grade i - grade j = 1 := by
  have h := congrArg (fun X => matrix X i j) (p.triple.lie_h_e_smul ℂ)
  change matrix ⁅grading m,E⁆ i j = matrix ((2 : ℂ) • E) i j at h
  rw [bracket, show matrix ((2 : ℂ) • E) = (2 : ℂ) • matrix E from
    map_smul LinearMap.toMatrix' _ E.val, Matrix.smul_apply, smul_eq_mul] at h
  have ht := mul_right_cancel₀ he h
  have ht' : ((grade i - grade j : ℤ) : ℂ) = 1 := by linear_combination ht / 2
  exact_mod_cast ht'

theorem Principal.lie_part (p : Principal E) (X : algebra m) (d : ℤ) :
    ⁅E, part d X⁆ = part (d+1) ⁅E,X⁆ := by
  apply matrix_injective
  ext i j
  rw [matrix_part, matrix_lie, matrix_lie, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← show (∑ _ : Index m, (0 : ℂ)) = 0 from Finset.sum_const_zero, ← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro k _
  rw [matrix_part, matrix_part]
  by_cases hik : matrix E i k = 0
  · rw [hik, zero_mul, zero_mul]
    by_cases hkj : matrix E k j = 0
    · simp [hkj]
    have := p.support hkj
    split_ifs <;> first | omega | simp
  have := p.support hik
  by_cases hkj : matrix E k j = 0
  · rw [hkj, mul_zero, mul_zero]
    split_ifs <;> first | omega | simp
  have := p.support hkj
  split_ifs <;> first | omega | simp

theorem Principal.bound (p : Principal E) (X : algebra m) (hx : ⁅E,X⁆ = 0) :
    AtLeast grade 0 (matrix X) := by
  intro i j hij
  by_contra hn
  let d := grade i - grade j
  have prim : p.triple.HasPrimitiveVectorWith (part d X) (2 * (d : ℂ)) := by
    refine ⟨?_, weight _ _, ?_⟩
    · intro hz
      have h : matrix (part d X) i j = 0 := by rw [hz]; rfl
      exact hn (by simpa [d] using h)
    rw [p.lie_part, hx]
    apply matrix_injective
    ext k l
    rw [matrix_part]
    change (if _ then (0 : ℂ) else 0) = 0
    simp
  obtain ⟨n,hn⟩ := prim.exists_nat
  have : 2 * d = (n : ℤ) := by exact_mod_cast hn
  change d < 0 at hij
  omega

/-- The Kostant section through the lowering element for this choice of raising element. -/
def Slice (E Z : algebra m) : Prop := ⁅E,Z - nilpotent m⁆ = 0

theorem Principal.sectionData [NeZero m] (p : Principal E) (hz : Slice E Z)
    (h : RealEllipticKillingStatement) {w : Fin m → ℝ} (ha : StrictAnti w) (hp : ∀ i, 0 < w i)
    {H : algebra m} (hc : CartanDual w H) (τ F : algebra m → algebra m)
    (hr : τ Z = Z) (hf : F Z = Z) :
    EllipticVector.SectionData EllipticKilling.matrix τ F (-Complex.I • H) Z (scaled w) (rescale m) := by
  apply EllipticKilling.sectionData h ha hp hc (dual_nilpotent h) _ τ F hr hf
  have he := p.bound _ hz
  rw [show matrix (Z - nilpotent m) = matrix Z - matrix (nilpotent m) from
    map_sub LinearMap.toMatrix' Z.val (nilpotent m).val] at he
  exact he

open EllipticKernel EllipticToral

theorem Fixed.quasi {X : algebra m} (hx : Fixed X) (i j : Index m) :
    star (matrix X (realIndex m i) (realIndex m j)) = matrix X i j := by
  rw [hx.real, realIndex]
  split
  · exact hx.diagram i j
  rfl

theorem slice_iff (E Z : algebra m) : Slice E Z ↔
    matrix E * (matrix Z - matrix (nilpotent m)) = (matrix Z - matrix (nilpotent m)) * matrix E := by
  unfold Slice
  rw [← matrix_injective.eq_iff, matrix_lie,
    show matrix (Z - nilpotent m) = matrix Z - matrix (nilpotent m) from
      map_sub LinearMap.toMatrix' Z.val (nilpotent m).val,
    show matrix (0 : algebra m) = 0 from map_zero LinearMap.toMatrix', sub_eq_zero]

theorem Principal.diagram (p : Principal E) (hz : Slice E Z) (F : algebra m → algebra m)
    (hf : ∀ x i j, matrix (F x) i j = matrix x (EllipticKernel.flip m i) (EllipticKernel.flip m j)) :
    Slice E (F Z) := by
  rw [slice_iff] at hz ⊢
  ext i j
  have he := congrArg (fun M : Mat m => M (EllipticKernel.flip m i) (EllipticKernel.flip m j)) hz
  simp only [EllipticVector.permute_mul, Matrix.sub_apply, p.raising.diagram,
    p.lowering.diagram] at he
  simpa only [Matrix.mul_apply, Matrix.sub_apply, hf] using he

/-- Uniqueness within a conjugacy class on the slice, restricted to one point. -/
def UniqueOnOrbit (G : Type*) [Group G] [MulAction G (algebra m)] (E Z : algebra m) : Prop :=
  ∀ g : G, Slice E (g • Z) → g • Z = Z

/-- When a translate is fixed, uniqueness in the slice gives a fixed section point. -/
theorem Principal.fixed {G : Type*} [Group G] [MulAction G (algebra m)]
    (p : Principal E) (hz : Slice E Z) (hu : UniqueOnOrbit G E Z)
    (F : algebra m → algebra m) (A : MulAut G)
    (hf : ∀ x i j, matrix (F x) i j = matrix x (EllipticKernel.flip m i) (EllipticKernel.flip m j))
    (he : ∀ (g : G) x, F (g • x) = A g • F x) (q : G) (hq : F (q • Z) = q • Z) :
    F Z = Z := by
  rw [he] at hq
  have h : ((A q)⁻¹ * q) • Z = F Z := by
    rw [mul_smul, ← hq, inv_smul_smul]
  have hs := p.diagram hz F hf
  rw [← h] at hs ⊢
  exact hu _ hs

end EllipticTriple

end Langlands.Endoscopy.Real
