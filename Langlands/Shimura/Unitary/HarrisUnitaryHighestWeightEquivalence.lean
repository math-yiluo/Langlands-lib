import Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient
import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.Archimedean.Kostant.Center
import Mathlib.Data.Fin.Tuple.Sort

/-! # Highest-weight uniqueness for the Harris unitary Lie algebra -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

open HarrisUnitaryLieAlgebra

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "sizes" => (fun _ : I => n)

private def unitaryMatrixLinearEquiv : Kostant.GLProd ℂ sizes ≃ₗ[ℂ] L where
  toFun := HarrisUnitaryLieAlgebra.mk
  invFun := HarrisUnitaryLieAlgebra.matrices
  left_inv := matrices_mk
  right_inv := mk_matrices
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def diagonalGrading : L :=
  HarrisUnitaryLieAlgebra.mk fun _ => Matrix.diagonal fun p => -((p.val : ℕ) : ℂ)

omit [Fintype I] in
private theorem lie_diagonalGrading_matrixUnit (j : I) (p q : Fin n) :
    ⁅(diagonalGrading : L), HarrisUnitaryLieAlgebra.mk (Kostant.unit ℂ sizes j p q)⁆ =
      (((q.val : ℝ) - (p.val : ℝ) : ℝ) : ℂ) •
        HarrisUnitaryLieAlgebra.mk (Kostant.unit ℂ sizes j p q) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  simp only [diagonalGrading, matrices_lie, matrices_smul, matrices_mk,
    Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Kostant.unit]
  by_cases hij : i = j
  · subst i
    rw [Pi.single_eq_same]
    ext a b
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hab : p = a ∧ q = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_natCast]
      ring
    · simp [hab]
  · rw [Pi.single_eq_of_ne hij]
    simp

omit [Fintype I] in
private theorem matrixUnit_strictUpper (j : I) {p q : Fin n} (hpq : p < q) :
    ∀ i a b, b ≤ a → Kostant.unit ℂ sizes j p q i a b = 0 := by
  intro i a b hab
  by_cases hij : i = j
  · subst i
    have h : ¬ (p = a ∧ q = b) := fun ⟨hpa, hqb⟩ =>
      (not_le_of_gt hpq) (by simpa [hpa, hqb] using hab)
    simp [Kostant.unit, h]
  · simp [Kostant.unit, Pi.single_eq_of_ne hij]

omit [Fintype I] in
private theorem matrixUnit_diag (j : I) (p : Fin n) :
    ∀ i a b, a ≠ b → Kostant.unit ℂ sizes j p p i a b = 0 := by
  intro i a b hab
  by_cases hij : i = j
  · subst i
    have h : ¬ (p = a ∧ p = b) := fun ⟨hpa, hpb⟩ => hab (hpa.symm.trans hpb)
    simp [Kostant.unit, h]
  · simp [Kostant.unit, Pi.single_eq_of_ne hij]

/-- Two irreducible representations of the Harris unitary Lie algebra with the same
upper triangular highest weight are intertwined by a linear equivalence. -/
theorem exists_equiv_of_harrisUnitaryHighestWeight {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hρ : IsIrreducibleLieRepresentation ρ) (hσ : IsIrreducibleLieRepresentation σ)
    (κ : I → Fin n → ℤ) (hv : IsHarrisUnitaryHighestWeight ρ κ) (hw : IsHarrisUnitaryHighestWeight σ κ) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ X v, e (ρ X v) = σ X (e v) := by
  obtain ⟨v, hv, hvup, hvdiag⟩ := hv
  obtain ⟨w, hw, hwup, hwdiag⟩ := hw
  let H : L := diagonalGrading
  let χ (X : L) : ℂ := ∑ j, ∑ p, (κ j p : ℂ) * X.matrices j p p
  have hHdiag (j : I) (p q : Fin n) (hpq : p ≠ q) : H.matrices j p q = 0 := by
    simp [H, diagonalGrading, Matrix.diagonal_apply_ne _ hpq]
  let J := Kostant.Coord sizes
  let e₀ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let height (c : J) : ℝ := (c.2.2.val : ℝ) - (c.2.1.val : ℝ)
  let e := (Tuple.sort (height ∘ e₀)).trans e₀
  let b := ((Kostant.glBasis ℂ sizes).map unitaryMatrixLinearEquiv).reindex e.symm
  let grade := height ∘ e
  have hgrade : Monotone grade := Tuple.monotone_sort (height ∘ e₀)
  have hb (i : Fin (Fintype.card J)) :
      b i = HarrisUnitaryLieAlgebra.mk
        (Kostant.unit ℂ sizes (e i).1 (e i).2.1 (e i).2.2) := by
    have h1 : b i = unitaryMatrixLinearEquiv (n := n) (I := I) ((Kostant.glBasis ℂ sizes) (e i)) := by
      simp [b]
    rw [h1, Kostant.glBasis_apply]
    rfl
  have hbracket (i : Fin (Fintype.card J)) : ⁅H, b i⁆ = (grade i : ℂ) • b i := by
    rw [hb]
    exact lie_diagonalGrading_matrixUnit (e i).1 (e i).2.1 (e i).2.2
  have hscalar (i : Fin (Fintype.card J)) (hi : 0 ≤ grade i) :
      ∃ c : ℂ, ρ (b i) v = c • v ∧ σ (b i) w = c • w := by
    rw [hb]
    rcases he : e i with ⟨j, p, q⟩
    by_cases hpq : p = q
    · subst q
      let X : L := HarrisUnitaryLieAlgebra.mk (Kostant.unit ℂ sizes j p p)
      exact ⟨χ X, hvdiag X (matrixUnit_diag j p), hwdiag X (matrixUnit_diag j p)⟩
    · have hle : (p.val : ℝ) ≤ (q.val : ℝ) := by
        apply sub_nonneg.mp
        simpa [grade, height, he] using hi
      have hle' : p ≤ q := by
        change p.val ≤ q.val
        exact_mod_cast hle
      have hu := matrixUnit_strictUpper j (lt_of_le_of_ne hle' hpq)
      let X : L := HarrisUnitaryLieAlgebra.mk (Kostant.unit ℂ sizes j p q)
      exact ⟨0, by simpa using hvup X hu, by simpa using hwup X hu⟩
  obtain ⟨f, -, hf⟩ := exists_intertwiner_of_matching_highest_vectors ρ σ hρ hσ v w hv hw
    H (χ H) (hvdiag H hHdiag) (hwdiag H hHdiag) b grade hgrade hbracket hscalar
  exact ⟨f, hf⟩

end Langlands.Shimura
