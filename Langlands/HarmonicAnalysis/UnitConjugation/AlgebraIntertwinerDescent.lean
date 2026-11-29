import Langlands.HarmonicAnalysis.UnitConjugation.MatrixUnitDescentBound
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.TensorProduct.Free

/-! # Quantitative descent of unit intertwiners in finite algebras -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Algebra.TensorProduct HarishChandraSchwartz Matrix Module TensorProduct
open scoped TensorProduct

universe u v w j k

section Matrix

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- Left multiplication in a specified basis as an algebra homomorphism. -/
def leftRegularMatrix (b : Basis ι F A) : A →ₐ[F] Matrix ι ι F :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul F A)

/-- The left regular matrix of a unit, with the matrix of the unit's inverse. -/
def leftRegularUnitMatrix (b : Basis ι F A) : Aˣ →* (Matrix ι ι F)ˣ :=
  Units.map (leftRegularMatrix b).toMonoidHom

private theorem leftRegularMatrix_tmul {E : Type j} [Field E] [Algebra F E]
    (b : Basis ι F A) (t : E) (a : A) :
    leftRegularMatrix (Algebra.TensorProduct.basis E b) (t ⊗ₜ[F] a) =
      t • (leftRegularMatrix b a).map (algebraMap F E) := by
  have ht : t ⊗ₜ[F] a = t • ((1 : E) ⊗ₜ[F] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul]
  congr 1
  change LinearMap.toMatrix (Algebra.TensorProduct.basis E b) (Algebra.TensorProduct.basis E b)
    (Algebra.lmul E (E ⊗[F] A) ((1 : E) ⊗ₜ[F] a)) = _
  rw [← Algebra.baseChange_lmul, LinearMap.toMatrix_baseChange]
  rfl

end Matrix

section Descent

variable {F : Type u} [NontriviallyNormedField F] {E : Type j} [NormedField E] [NormedAlgebra F E]
  {A : Type v} [Ring A] [Algebra F A] {ι : Type w} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : Type k} [Fintype J] [DecidableEq J]

/-- A bounded unit intertwiner after finite scalar extension implies a bounded
unit intertwiner over the base field. Sizes use left regular matrices in a
basis and its scalar extension. -/
def AlgebraIntertwinerDescentProperty (b : Basis ι F A) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y : A) (r : ℝ), 1 ≤ r → ∀ h : (E ⊗[F] A)ˣ,
    (h : E ⊗[F] A) * ((1 : E) ⊗ₜ[F] x) = ((1 : E) ⊗ₜ[F] y) * (h : E ⊗[F] A) →
    glNorm (leftRegularUnitMatrix (Algebra.TensorProduct.basis E b) h) ≤ r →
    ∃ g : Aˣ, (g : A) * x = y * (g : A) ∧
      glNorm (leftRegularUnitMatrix b g) ≤ C * (r * r) ^ Fintype.card ι

/-- Let `F` be a complete nontrivially normed ultrametric field, `E` a finite extension
with a compatible ultrametric norm, and `A` an `F`-algebra with a nonempty finite basis
`b`. A bounded unit intertwiner after scalar extension to `E` implies a bounded unit
intertwiner over the base field, with one constant for all intertwined pairs, size bounds
and extension units. Sizes use left regular matrices in `b` and its scalar extension. -/
def AlgebraIntertwinerDescentStatement [CompleteSpace F] [IsUltrametricDist F]
    [IsUltrametricDist E] [FiniteDimensional F E] (b : Basis ι F A) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y : A) (r : ℝ), 1 ≤ r → ∀ h : (E ⊗[F] A)ˣ,
    (h : E ⊗[F] A) * ((1 : E) ⊗ₜ[F] x) = ((1 : E) ⊗ₜ[F] y) * (h : E ⊗[F] A) →
    glNorm (leftRegularUnitMatrix (Algebra.TensorProduct.basis E b) h) ≤ r →
    ∃ g : Aˣ, (g : A) * x = y * (g : A) ∧
      glNorm (leftRegularUnitMatrix b g) ≤ C * (r * r) ^ Fintype.card ι

private theorem basis_coefficients_sum_tmul (e : Basis J F E) (w : J → A) (j : J) :
    (TensorProduct.equivFinsuppOfBasisLeft e (∑ i, e i ⊗ₜ[F] w i)) j = w j := by
  classical
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_sum, map_sum, Finset.sum_eq_single j]
  · simp [Basis.coord_apply]
  · intro i _ hi
    simp [Basis.coord_apply, Finsupp.single_eq_of_ne (Ne.symm hi)]
  · simp

omit [DecidableEq J] in
private theorem coord_sum_smul_algebraMap (e : Basis J F E) (v : J → F) (k : J) :
    e.coord k (∑ j, (e j) * algebraMap F E (v j)) = v k := by
  classical
  rw [map_sum, Finset.sum_eq_single k]
  · rw [mul_comm, ← Algebra.smul_def, map_smul, Basis.coord_apply, Basis.repr_self]
    simp [smul_eq_mul]
  · intro j _ hjk
    rw [mul_comm, ← Algebra.smul_def, map_smul, Basis.coord_apply, Basis.repr_self]
    simp [Finsupp.single_eq_of_ne (Ne.symm hjk)]
  · simp

variable [CompleteSpace F] [IsUltrametricDist F] [IsUltrametricDist E]

theorem algebraIntertwinerDescent [FiniteDimensional F E] (b : Basis ι F A) (e : Basis J F E) :
    AlgebraIntertwinerDescentStatement (E := E) b := by
  classical
  let d := Fintype.card ι
  let B := ∑ j : J, ‖e j‖
  let D := 1 + ∑ j : J, ‖(e.coord j).toContinuousLinearMap‖
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨C, hC, hDesc⟩ := matrixUnitDescentBound.{u, j, w, k} (F := F) (ι := ι) (J := J)
    B (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨C * D ^ d, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD), ?_⟩
  intro x y r hr h hInter hBound
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left e (h : E ⊗[F] A)
  have hRep : (∑ j, e j ⊗ₜ[F] c j) = (h : E ⊗[F] A) := by
    simpa only [Finsupp.sum_fintype c _ (fun i => TensorProduct.tmul_zero (R := F) A (e i))] using hc
  have hRepInter : (∑ j, e j ⊗ₜ[F] (c j * x)) = ∑ j, e j ⊗ₜ[F] (y * c j) := by
    rw [← hRep, Finset.sum_mul, Finset.mul_sum] at hInter
    simpa only [tmul_mul_tmul, mul_one, one_mul] using hInter
  have hCoeff (j : J) : c j * x = y * c j := by
    have h := congrArg (fun a : E ⊗[F] A => (TensorProduct.equivFinsuppOfBasisLeft e a) j) hRepInter
    simpa only [basis_coefficients_sum_tmul] using h
  let L := leftRegularMatrix b
  let U := leftRegularUnitMatrix (Algebra.TensorProduct.basis E b) h
  have hMatrix : (U : Matrix ι ι E) = ∑ j, e j • (L (c j)).map (algebraMap F E) := by
    change leftRegularMatrix (Algebra.TensorProduct.basis E b) (h : E ⊗[F] A) = _
    rw [← hRep, map_sum]
    simp only [leftRegularMatrix_tmul, L]
  have hCEntry (j : J) : entryNorm (L (c j)) ≤ D * r := by
    apply entryNorm_le
    intro i k
    have hEntry : (e.coord j) ((U : Matrix ι ι E) i k) = L (c j) i k := by
      rw [hMatrix]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      exact coord_sum_smul_algebraMap e _ j
    rw [← hEntry]
    have hNorm := (e.coord j).toContinuousLinearMap.le_opNorm ((U : Matrix ι ι E) i k)
    refine hNorm.trans (mul_le_mul ?_ ((norm_le_glNorm U i k).trans hBound) (norm_nonneg _)
      (zero_le_one.trans hD))
    exact (Finset.single_le_sum (fun l _ => norm_nonneg ((e.coord l).toContinuousLinearMap))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have hrD : 1 ≤ D * r := one_le_mul_of_one_le_of_one_le hD hr
  obtain ⟨v, g₀, hg₀, hSize⟩ := hDesc E (fun j => L (c j)) e U r (D * r)
    (fun j => Finset.single_le_sum (fun l _ => norm_nonneg (e l)) (Finset.mem_univ j)) hr hrD
    ((le_max_right _ _).trans hBound) hCEntry hMatrix
  let a : A := ∑ j, v j • c j
  have ha : L a = (g₀ : Matrix ι ι F) := by rw [hg₀, map_sum]; simp only [map_smul]
  have hu : IsUnit a := by
    have h := g₀.isUnit
    rw [← ha] at h
    change IsUnit (LinearMap.toMatrixAlgEquiv b (Algebra.lmul F A a)) at h
    exact Algebra.lmul_isUnit_iff.mp ((isUnit_map_iff (LinearMap.toMatrixAlgEquiv b) _).mp h)
  let g := hu.unit
  have hg : (g : A) = a := hu.unit_spec
  have hGU : leftRegularUnitMatrix b g = g₀ := Units.ext <| by
    change L (g : A) = (g₀ : Matrix ι ι F)
    rw [hg, ha]
  refine ⟨g, ?_, ?_⟩
  · rw [hg]
    simp only [a, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hCoeff]
  · rw [hGU]
    calc
      _ ≤ C * (D * r * r) ^ d := hSize
      _ = C * D ^ d * (r * r) ^ d := by rw [mul_assoc D, mul_pow]; ring

theorem algebraIntertwinerDescent_of_extensionBasis (b : Basis ι F A) (e : Basis J F E) :
    AlgebraIntertwinerDescentProperty (E := E) b := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_basis e
  let d := Fintype.card ι
  let B := ∑ j : J, ‖e j‖
  let D := 1 + ∑ j : J, ‖(e.coord j).toContinuousLinearMap‖
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨C, hC, hDesc⟩ := fixedExtensionMatrixUnitDescentBound (F := F) (E := E) (ι := ι) (J := J)
    B (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨C * D ^ d, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD), ?_⟩
  intro x y r hr h hInter hBound
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left e (h : E ⊗[F] A)
  have hRep : (∑ j, e j ⊗ₜ[F] c j) = (h : E ⊗[F] A) := by
    simpa only [Finsupp.sum_fintype c _ (fun i => TensorProduct.tmul_zero (R := F) A (e i))] using hc
  have hRepInter : (∑ j, e j ⊗ₜ[F] (c j * x)) = ∑ j, e j ⊗ₜ[F] (y * c j) := by
    rw [← hRep, Finset.sum_mul, Finset.mul_sum] at hInter
    simpa only [tmul_mul_tmul, mul_one, one_mul] using hInter
  have hCoeff (j : J) : c j * x = y * c j := by
    have h := congrArg (fun a : E ⊗[F] A => (TensorProduct.equivFinsuppOfBasisLeft e a) j) hRepInter
    simpa only [basis_coefficients_sum_tmul] using h
  let L := leftRegularMatrix b
  let U := leftRegularUnitMatrix (Algebra.TensorProduct.basis E b) h
  have hMatrix : (U : Matrix ι ι E) = ∑ j, e j • (L (c j)).map (algebraMap F E) := by
    change leftRegularMatrix (Algebra.TensorProduct.basis E b) (h : E ⊗[F] A) = _
    rw [← hRep, map_sum]
    simp only [leftRegularMatrix_tmul, L]
  have hCEntry (j : J) : entryNorm (L (c j)) ≤ D * r := by
    apply entryNorm_le
    intro i k
    have hEntry : (e.coord j) ((U : Matrix ι ι E) i k) = L (c j) i k := by
      rw [hMatrix]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      exact coord_sum_smul_algebraMap e _ j
    rw [← hEntry]
    have hNorm := (e.coord j).toContinuousLinearMap.le_opNorm ((U : Matrix ι ι E) i k)
    refine hNorm.trans (mul_le_mul ?_ ((norm_le_glNorm U i k).trans hBound) (norm_nonneg _)
      (zero_le_one.trans hD))
    exact (Finset.single_le_sum (fun l _ => norm_nonneg ((e.coord l).toContinuousLinearMap))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have hrD : 1 ≤ D * r := one_le_mul_of_one_le_of_one_le hD hr
  obtain ⟨v, g₀, hg₀, hSize⟩ := hDesc (fun j => L (c j)) e U r (D * r)
    (fun j => Finset.single_le_sum (fun l _ => norm_nonneg (e l)) (Finset.mem_univ j)) hr hrD
    ((le_max_right _ _).trans hBound) hCEntry hMatrix
  let a : A := ∑ j, v j • c j
  have ha : L a = (g₀ : Matrix ι ι F) := by rw [hg₀, map_sum]; simp only [map_smul]
  have hu : IsUnit a := by
    have h := g₀.isUnit
    rw [← ha] at h
    change IsUnit (LinearMap.toMatrixAlgEquiv b (Algebra.lmul F A a)) at h
    exact Algebra.lmul_isUnit_iff.mp ((isUnit_map_iff (LinearMap.toMatrixAlgEquiv b) _).mp h)
  let g := hu.unit
  have hg : (g : A) = a := hu.unit_spec
  have hGU : leftRegularUnitMatrix b g = g₀ := Units.ext <| by
    change L (g : A) = (g₀ : Matrix ι ι F)
    rw [hg, ha]
  refine ⟨g, ?_, ?_⟩
  · rw [hg]
    simp only [a, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hCoeff]
  · rw [hGU]
    calc
      _ ≤ C * (D * r * r) ^ d := hSize
      _ = C * D ^ d * (r * r) ^ d := by rw [mul_assoc D, mul_pow]; ring

end Descent

end Langlands.HarmonicAnalysis.UnitConjugation
