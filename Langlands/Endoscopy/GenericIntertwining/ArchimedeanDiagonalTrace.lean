import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelDegrees
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootCoordinates
import Langlands.Shimura.Unitary.Positivity

/-! # Trace normalization on the split classical lattice -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits SmoothModel
open scoped _root_.Matrix Classical

variable {n : ℕ} (κ : Kind) (K : Type*) [RCLike K]

private theorem trace_diagonal (x y : Fin n → ℝ) :
    traceForm (Matrix.diagonal fun i => algebraMap ℝ K (x i))
      (Matrix.diagonal fun i => algebraMap ℝ K (y i)) =
        (n : ℝ) * Module.finrank ℝ K * ∑ i, x i * y i := by
  let b := Module.finBasis ℝ K
  have coord (a : ℝ) (k : Fin (Module.finrank ℝ K)) :
      b.repr (algebraMap ℝ K a * b k) k = a := by
    rw [← Algebra.smul_def, map_smul]
    simp
  rw [traceForm, Matrix.diagonal_mul_diagonal,
    LinearMap.trace_eq_matrix_trace ℝ (b.matrix (Fin n) (Fin n)), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.matrix_apply,
    LinearMap.mulLeft_apply, Langlands.Shimura.matrix_repr_apply, Matrix.mul_single_apply_same,
    Matrix.diagonal_apply_eq, ← map_mul, coord, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Finset.mul_sum, mul_assoc]

private theorem left_sum (x y : Lattice n) :
    (∑ i : Coord κ n, if hi : i.val < n then x ⟨i.val, hi⟩ * y ⟨i.val, hi⟩ else 0) =
      dotProduct x y := by
  let f (i : Coord κ n) := if hi : i.val < n then x ⟨i.val, hi⟩ * y ⟨i.val, hi⟩ else 0
  have hinj : Function.Injective (left κ : Fin n → Coord κ n) :=
    fun _ _ he => Fin.ext (congrArg (fun i : Coord κ n => i.val) he)
  change ∑ i, f i = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (left κ : Fin n → Coord κ n)))
      (f := f) ?_, Finset.sum_image hinj.injOn]
  · exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt
  intro i _ hi
  refine dite_eq_right fun h => hi ?_
  exact Finset.mem_image.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- In the defining representation each non-linear coordinate occurs with
its opposite. The central coordinate of the odd orthogonal group contributes zero. -/
theorem exponent_dot (x y : Lattice n) :
    (∑ i : Coord κ n, exponent κ x i * exponent κ y i) =
      (if κ = .linear then 1 else 2 : ℤ) * dotProduct x y := by
  by_cases hk : κ = .linear
  · subst κ
    rw [ite_eq_left rfl, one_mul]
    exact Finset.sum_congr rfl fun i _ => by
      have hi : i.val < n := i.isLt
      simp only [exponent, dite_eq_left hi]
      rfl
  let f (i : Coord κ n) := if hi : i.val < n then x ⟨i.val, hi⟩ * y ⟨i.val, hi⟩ else 0
  have he (i : Coord κ n) : exponent κ x i * exponent κ y i = f i + f i.rev := by
    by_cases h : i.val < n
    · have hm : ¬ i.rev.val < n := rev_left_not_lt κ hk (⟨i.val, h⟩ : Fin n)
      simp only [exponent, f, dite_eq_left h, dite_eq_right hm, add_zero]
    by_cases h' : i.rev.val < n
    · simp only [exponent, f, dite_eq_right h, dite_eq_left h', zero_add, neg_mul_neg]
    · simp only [exponent, f, dite_eq_right h, dite_eq_right h', zero_add, zero_mul]
  simp_rw [he]
  rw [Finset.sum_add_distrib, show (∑ i, f (Fin.rev i)) = ∑ i, f i from
    Equiv.sum_comp Fin.revPerm f, ite_eq_right hk, two_mul]
  exact congrArg₂ (· + ·) (left_sum κ x y) (left_sum κ x y)

/-- Coefficient of the ordinary lattice dot product in the real regular trace. -/
def traceFactor (n : ℕ) : ℝ :=
  (κ.dim n : ℝ) * Module.finrank ℝ K * (if κ = .linear then 1 else 2)

theorem trace_splitMatrix (x y : Lattice n) :
    traceForm (splitMatrix κ K x) (splitMatrix κ K y) =
      traceFactor κ K n * (dotProduct x y : ℤ) := by
  rw [splitMatrix, splitMatrix, trace_diagonal, traceFactor, mul_assoc]
  have h := congrArg (Int.cast : ℤ → ℝ) (exponent_dot κ x y)
  push_cast at h
  rw [h]
  ring

/-- The field degree `e` measures the exponent of the normalized absolute
value on positive reals. It can differ from the dimension of `K` over `ℝ`. -/
def diagonalScale (n : ℕ) (e : ℝˣ) : ℝˣ :=
  if h : traceFactor κ K n ≠ 0 then Units.mk0 _ h / e else 1

theorem diagonalScale_mul (e : ℝˣ) (x y : Lattice n) :
    (diagonalScale κ K n e).val⁻¹ * traceForm (splitMatrix κ K x) (splitMatrix κ K y) =
      e.val * (dotProduct x y : ℤ) := by
  by_cases hn : n = 0
  · subst n
    simp [trace_splitMatrix, dotProduct]
  have hd : 0 < κ.dim n := by cases κ <;> simp only [Kind.dim] <;> omega
  have hf : traceFactor κ K n ≠ 0 := by
    have hr : 0 < Module.finrank ℝ K := Module.finrank_pos
    unfold traceFactor
    split <;> positivity
  rw [trace_splitMatrix, diagonalScale, dite_eq_left hf, Units.val_div_eq_div_val, Units.val_mk0]
  field_simp

variable {κ K} [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R} {L : Levi κ n}

theorem SplitMatrices.traceTwist_eval (h : SplitMatrices L S) (e : ℝˣ)
    {x y : Lattice n} (hx : x ∈ L.splitCenter) (hy : y ∈ L.splitCenter) :
    RootSpectrum.traceTwist S (diagonalScale κ K n e) (h.eval x) (h.eval y) =
      (e.val : ℂ) * (dotProduct x y : ℤ) := by
  change (((diagonalScale κ K n e).val⁻¹ * S.splitTraceForm (h.eval x) (h.eval y) : ℝ) : ℂ) = _
  rw [S.splitTraceForm_apply, h.coe_eval hx, h.coe_eval hy, diagonalScale_mul]
  push_cast
  rfl

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
