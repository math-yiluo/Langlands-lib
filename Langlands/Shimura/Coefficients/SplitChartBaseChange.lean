import Langlands.Algebra.UnitaryDiscriminant.Lifts
import Langlands.Shimura.Coefficients.RegularHighestWeight
import Langlands.Shimura.Unitary.ComplexMatrixSplitting
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower

/-! # Base change and comparison of split matrix charts -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open scoped TensorProduct

variable {k A S T J : Type} [Field k] [Ring A] [Algebra k A] [Field S] [Algebra k S]
  {σ : AlgebraInvolution k A} {n : ℕ} [Fintype J] [DecidableEq J] (χ : SplitChart σ S J n)
  [Field T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]

private def extendMatrix :
    T ⊗[S] Matrix (Fin n) (Fin n) S ≃ₐ[T] Matrix (Fin n) (Fin n) T :=
  (ComplexMatrix.tensorAlgEquiv S T S n).trans ((Algebra.TensorProduct.rid S T T).mapMatrix)

private theorem extendMatrix_tmul (t : T) (M : Matrix (Fin n) (Fin n) S) :
    extendMatrix (S := S) (n := n) (t ⊗ₜ[S] M) = t • M.map (algebraMap S T) := by
  ext i j
  change (Algebra.TensorProduct.rid S T T) (t ⊗ₜ[S] M i j) = t * algebraMap S T (M i j)
  rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]

/-- Extend the matrix chart over a further field. -/
def SplitChart.extendEquiv : T ⊗[k] A ≃ₐ[T] (J → Matrix (Fin n) (Fin n) T) :=
  (baseChangeTowerEquiv k S T A).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) χ.equiv).trans
      ((Algebra.TensorProduct.piRight S T T (fun _ : J => Matrix (Fin n) (Fin n) S)).trans
        (AlgEquiv.piCongrRight (fun _ => extendMatrix (S := S) (n := n)))))

@[simp] theorem SplitChart.extendEquiv_tmul (t : T) (a : A) (j : J) :
    χ.extendEquiv (t ⊗ₜ[k] a) j =
      t • (χ.equiv ((1 : S) ⊗ₜ[k] a) j).map (algebraMap S T) := by
  change extendMatrix (S := S) (n := n) (t ⊗ₜ[S] χ.equiv (1 ⊗ₜ[k] a) j) = _
  exact extendMatrix_tmul t _

/-- The extension of a split chart retains the same involution pairing. -/
def SplitChart.extend : SplitChart σ T J n where
  equiv := χ.extendEquiv
  conj := χ.conj
  involution_eq X j i l := by
    induction X using TensorProduct.inductionOn with
    | tmul t a =>
      rw [baseChange_tmul, χ.extendEquiv_tmul, χ.extendEquiv_tmul]
      simp only [Matrix.smul_apply, Matrix.map_apply]
      rw [← baseChange_tmul σ S (1 : S) a, χ.involution_eq]
    | add X Y hX hY =>
      simp only [(σ.baseChange T).apply_add, map_add, Pi.add_apply, Matrix.add_apply, hX, hY]

/-- Scalar extension in the enlarged split chart is entrywise. -/
theorem SplitChart.extend_changeCoefficients (X : S ⊗[k] A) (j : J) :
    χ.extend.equiv (changeCoefficients (IsScalarTower.toAlgHom k S T) X) j =
      (χ.equiv X j).map (algebraMap S T) := by
  induction X using TensorProduct.inductionOn with
  | tmul s a =>
    rw [changeCoefficients_tmul]
    change χ.extendEquiv (algebraMap S T s ⊗ₜ[k] a) j = (χ.equiv (s ⊗ₜ[k] a) j).map (algebraMap S T)
    rw [χ.extendEquiv_tmul, show s ⊗ₜ[k] a = s • ((1 : S) ⊗ₜ[k] a) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
    ext i l
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.smul_apply, _root_.map_mul]
  | add X Y hX hY =>
    simp only [map_add, Pi.add_apply]
    ext i l
    simp only [Matrix.add_apply, Matrix.map_apply, _root_.map_add]
    exact congrArg₂ (· + ·) (congrFun (congrFun hX i) l) (congrFun (congrFun hY i) l)

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura

open scoped Classical

/-- A surjective coordinate of a finite product of full matrix algebras is evaluation at one
factor followed by an inner matrix change of basis. -/
theorem exists_factor_conjugation {S J : Type} [Field S] [Fintype J] {n : ℕ} (hn : 0 < n)
    (f : (J → Matrix (Fin n) (Fin n) S) →ₐ[S] Matrix (Fin n) (Fin n) S)
    (hf : Function.Surjective f) :
    ∃ (j : J) (P : (Matrix (Fin n) (Fin n) S)ˣ), ∀ X,
      f X = (P : Matrix (Fin n) (Fin n) S) * X j * (↑P⁻¹ : Matrix (Fin n) (Fin n) S) := by
  classical
  let M := Matrix (Fin n) (Fin n) S
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e (j : J) : J → M := Pi.single j (1 : M)
  have he : ∑ j, e j = 1 := LinearMap.sum_single_apply (fun _ : J => M) (1 : J → M)
  have hsum : ∑ j, f (e j) = 1 := (map_sum f e Finset.univ).symm.trans (by rw [he, map_one])
  obtain ⟨j, hj⟩ : ∃ j, f (e j) ≠ 0 := by
    by_contra h
    push Not at h
    exact zero_ne_one (by simpa only [h, Finset.sum_const_zero] using hsum)
  have hce : f (e j) ∈ Set.center M := by
    rw [Semigroup.mem_center_iff]
    intro Y
    obtain ⟨X, rfl⟩ := hf Y
    rw [← map_mul, ← map_mul]
    congr 1
    funext l
    change X l * e j l = e j l * X l
    by_cases h : l = j <;> simp [e, h]
  rw [Matrix.center_eq_range] at hce
  obtain ⟨a, ha⟩ := hce
  have ha0 : a ≠ 0 := by
    intro h
    apply hj
    rw [← ha, h, map_zero]
  have hsq : f (e j) * f (e j) = f (e j) := by
    rw [← map_mul]
    congr 1
    funext l
    change e j l * e j l = e j l
    by_cases h : l = j <;> simp [e, h]
  have ha1 : a = 1 := by
    rw [← ha, ← map_mul] at hsq
    have H := congrArg (fun N : M => N ⟨0, hn⟩ ⟨0, hn⟩) hsq
    have hh : a * a = a * 1 := by simpa [Matrix.scalar_apply] using H
    exact mul_left_cancel₀ ha0 hh
  have h1 : f (e j) = 1 := by rw [← ha, ha1, map_one]
  let g : M →ₐ[S] M :=
    { toFun := fun N => f (Pi.single j N)
      map_one' := h1
      map_zero' := by simp
      map_add' := fun X Y => by rw [Pi.single_add, map_add]
      map_mul' := fun X Y => by rw [Pi.single_mul, map_mul]
      commutes' := fun a => by
        have hs : Pi.single j (algebraMap S M a) = a • e j := by
          simp only [Algebra.algebraMap_eq_smul_one, Pi.single_smul, e]
        rw [hs, map_smul, h1, Algebra.algebraMap_eq_smul_one] }
  have hdecomp (X : J → M) : f X = g (X j) := by
    change f X = f (Pi.single j (X j))
    have hsingle : Pi.single j (X j) = e j * X := by
      simpa only [e, one_mul] using (Pi.single_mul_left (i := j) (f := X) (1 : M))
    rw [hsingle, map_mul, h1, one_mul]
  obtain ⟨P, hP⟩ := UnitaryDiscriminant.exists_unit_conj_of_algHom g
  exact ⟨j, P, fun X => (hdecomp X).trans (hP (X j))⟩

end Langlands.Shimura
