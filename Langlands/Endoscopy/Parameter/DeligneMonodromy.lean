import Langlands.Endoscopy.Parameter.LocalGL
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind
open Matrix.SpecialLinearGroup

universe u
variable {W : Type u} [Group W] {N : ℕ}

/-- The upper root subgroup in the Deligne copy of SL₂. -/
def deligneRoot (z : ℂ) : SL₂ := ⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem diagonal_root (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    diag2 a ha * deligneRoot z = deligneRoot (a ^ 2 * z) * diag2 a ha := by
  apply Subtype.ext
  rw [coe_mul, coe_mul, diag2_coe' ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deligneRoot, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

variable [TopologicalSpace W]

abbrev rootAction (φ : LRep nonarchimedean W N) (z : ℂ) :=
  (φ.val (deligneIn nonarchimedean W (deligneRoot z))).val

/-- The upper nilpotent acting through the Deligne factor of the L-parameter. -/
def deligneMonodromy (φ : LRep nonarchimedean W N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => deriv (fun z => rootAction φ z i j) 0

theorem hasDerivAt_rootAction (φ : LRep nonarchimedean W N) (i j : Fin N) :
    HasDerivAt (fun z => rootAction φ z i j) (deligneMonodromy φ i j) 0 := by
  apply DifferentiableAt.hasDerivAt
  obtain ⟨p, hp⟩ := φ.property.2.2 i j
  simp only [rootAction, hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact differentiableAt_const _
  | add p q h k => simp only [map_add]; exact h.add k
  | mul_X p x h =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply h.mul
    obtain ⟨r, s⟩ := x
    fin_cases r <;> fin_cases s <;> simp [entries, deligneRoot]

/-- Differentiate an intertwining relation allowing a rescaling of the root parameter. -/
theorem deligneMonodromy_intertwine {M : ℕ} (φ : LRep nonarchimedean W N)
    (ψ : LRep nonarchimedean W M) (A : Matrix (Fin M) (Fin N) ℂ) (c : ℂ)
    (h : ∀ z, A * rootAction φ z = rootAction ψ (c * z) * A) :
    A * deligneMonodromy φ = (c • deligneMonodromy ψ) * A := by
  ext i j
  have hl : HasDerivAt (fun z => (A * rootAction φ z) i j)
      ((A * deligneMonodromy φ) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_rootAction φ k j).const_mul _
  simp only [h] at hl
  apply hl.unique
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.mul_const
  rw [mul_comm c (deligneMonodromy ψ i k)]
  exact HasDerivAt.comp 0 (by simpa using hasDerivAt_rootAction ψ i k)
    (hasDerivAt_const_mul c)

theorem deligneMonodromy_scale (φ : LRep nonarchimedean W N) (w : W) (a : ℂ) (ha : a ≠ 0) :
    (φ.val (w, diag2 a ha)).val * deligneMonodromy φ =
      (a ^ 2 • deligneMonodromy φ) * (φ.val (w, diag2 a ha)).val := by
  apply deligneMonodromy_intertwine
  intro z
  have e : (w, diag2 a ha) * deligneIn nonarchimedean W (deligneRoot z) =
      deligneIn nonarchimedean W (deligneRoot (a ^ 2 * z)) * (w, diag2 a ha) := by
    change (w * 1, diag2 a ha * deligneRoot z) = (1 * w, deligneRoot (a ^ 2 * z) * diag2 a ha)
    rw [mul_one, one_mul, diagonal_root]
  simpa only [map_mul, Units.val_mul] using congrArg (fun x => (φ.val x).val) e

/-- Conjugation by the diagonal element of first entry 2 scales the kth power
by 4^k. Only finitely many such weights occur in the space of matrices. -/
theorem deligneMonodromy_nilpotent (φ : LRep nonarchimedean W N) :
    IsNilpotent (deligneMonodromy φ) := by
  let A := φ.val (1, diag2 (2 : ℂ) (by norm_num))
  let X := deligneMonodromy φ
  let T := (LinearMap.mulRight ℂ (A⁻¹).val).comp (LinearMap.mulLeft ℂ A.val)
  have h : A.val * X = ((4 : ℂ) • X) * A.val := by
    simpa only [show (2 : ℂ)^2 = 4 by norm_num] using
      deligneMonodromy_scale φ 1 2 (by norm_num)
  have hp (k : ℕ) : A.val * X ^ k = ((4 : ℂ)^k • X ^ k) * A.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, smul_mul_assoc,
        mul_smul_comm, smul_smul, ← pow_succ, ← pow_succ]
  have hinj : Function.Injective (fun k : ℕ => (4 : ℂ)^k) := by
    intro i j e
    apply (pow_right_strictMono₀ (show 1 < (4 : ℕ) by decide)).injective
    change (4 : ℂ)^i = 4^j at e
    change (4 : ℕ)^i = 4^j
    exact_mod_cast e
  by_contra hn
  apply Set.infinite_range_of_injective hinj
  apply (Module.End.finite_hasEigenvalue T).subset
  rintro _ ⟨k, rfl⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := X ^ k)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun e => hn ⟨k, e⟩⟩
  change A.val * X ^ k * (A⁻¹).val = _
  rw [hp, mul_assoc, Units.mul_inv, mul_one]

end Langlands.Endoscopy.Parameter
