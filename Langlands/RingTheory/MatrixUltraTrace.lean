import Langlands.RingTheory.ComplexUltraproduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Filter.Finite

/-! # Transfer of bounded matrix traces through an ultraproduct -/

noncomputable section

namespace Langlands

open Filter Function Matrix

variable {ι J R : Type*} [Ring R] {K : ι → Type*} [∀ i, Field (K i)]
    {L : Type*} [Field L] (q : (∀ i, K i) →+* L) {m : ℕ}

/-- Apply the field quotient to each entry of a family of square matrices. -/
def matrixUltra (m : ℕ) : (∀ i, Matrix (Fin m) (Fin m) (K i)) →+* Matrix (Fin m) (Fin m) L :=
  q.mapMatrix.comp Matrix.piRingEquiv.symm.toRingHom

theorem trace_matrixUltra (x : ∀ i, Matrix (Fin m) (Fin m) (K i)) :
    (matrixUltra q m x).trace = q (fun i => (x i).trace) := by
  let y := Matrix.piRingEquiv.symm x
  change (y.map q).trace = _
  rw [← AddMonoidHom.map_trace]
  congr 1
  ext i
  simp [trace, Finset.sum_apply, y]

variable {u : Ultrafilter ι} (hz : ∀ x, q x = 0 ↔ ∀ᶠ i in u, x i = 0)

include hz in
theorem matrixUltra_eq_of_eventuallyEq {x y : ∀ i, Matrix (Fin m) (Fin m) (K i)}
    (h : ∀ᶠ i in u, x i = y i) : matrixUltra q m x = matrixUltra q m y := by
  rw [← sub_eq_zero, ← map_sub]
  ext j k
  change q (fun i => (x - y) i j k) = 0
  rw [hz]
  filter_upwards [h] with i hi
  simp [hi]

include hz in
private theorem eventually_trace_sum_eq_zero (s : Finset J) (a : J → R)
    (c : J → ∀ i, K i)
    (h : ∀ φ : R →+* Matrix (Fin m) (Fin m) L,
      ∑ j ∈ s, q (c j) * (φ (a j)).trace = 0) :
    ∀ᶠ i in u, ∀ ψ : R →+* Matrix (Fin m) (Fin m) (K i),
      ∑ j ∈ s, c j i * (ψ (a j)).trace = 0 := by
  classical
  by_contra hn
  have hbad := Ultrafilter.eventually_not.mpr hn
  push Not at hbad
  let P (i : ι) := ∃ ψ : R →+* Matrix (Fin m) (Fin m) (K i),
      ∑ j ∈ s, c j i * (ψ (a j)).trace ≠ 0
  let f (x : R) (i : ι) := if hi : P i then hi.choose x else 0
  let φ : R →+* Matrix (Fin m) (Fin m) L :=
    { toFun := fun x => matrixUltra q m (f x)
      map_zero' := by
        rw [← map_zero (matrixUltra q m)]
        apply matrixUltra_eq_of_eventuallyEq q hz
        filter_upwards [hbad] with i hi
        simp [f, show P i from hi]
      map_one' := by
        rw [← map_one (matrixUltra q m)]
        apply matrixUltra_eq_of_eventuallyEq q hz
        filter_upwards [hbad] with i hi
        simp [f, show P i from hi]
      map_add' := by
        intro x y
        rw [← map_add]
        apply matrixUltra_eq_of_eventuallyEq q hz
        filter_upwards [hbad] with i hi
        simp [f, show P i from hi]
      map_mul' := by
        intro x y
        rw [← map_mul]
        apply matrixUltra_eq_of_eventuallyEq q hz
        filter_upwards [hbad] with i hi
        simp [f, show P i from hi] }
  have he : q (∑ j ∈ s, c j * (fun i => (f (a j) i).trace)) = 0 := by
    simp only [map_sum, map_mul, ← trace_matrixUltra]
    exact h φ
  obtain ⟨i, hi, hi'⟩ := (hbad.and ((hz _).mp he)).exists
  exact hi.choose_spec (by simpa [f, show P i from hi, Finset.sum_apply] using hi')

open Module

variable {A B : Type*} [Ring A] [Algebra L A] [Ring B] [Algebra L B]

theorem exists_algHom_of_integral_basis (b : Basis J ℤ R) (v : Basis J L A)
    (j : R →+* A) (hj : ∀ i, j (b i) = v i) (φ : R →+* B) :
    ∃ ψ : A →ₐ[L] B, ∀ x, ψ (j x) = φ x := by
  let f := v.constr L (φ ∘ b)
  have he (x : R) : f (j x) = φ x := by
    have H : (f.restrictScalars ℤ).comp j.toAddMonoidHom.toIntLinearMap =
        φ.toAddMonoidHom.toIntLinearMap := by
      apply b.ext
      intro i
      change f (j (b i)) = φ (b i)
      rw [hj, show f (v i) = (φ ∘ b) i from v.constr_basis _ _ _]
      rfl
    exact DFunLike.congr_fun H x
  have h1 : f 1 = 1 := by simpa using he 1
  have hm (x y : A) : f (x * y) = f x * f y := by
    suffices f.comp (LinearMap.mulLeft L x) = (LinearMap.mulLeft L (f x)).comp f from
      DFunLike.congr_fun this y
    apply v.ext
    intro i
    suffices f.comp (LinearMap.mulRight L (v i)) = (LinearMap.mulRight L (f (v i))).comp f from
      DFunLike.congr_fun this x
    apply v.ext
    intro k
    change f (v k * v i) = f (v k) * f (v i)
    rw [← hj, ← hj, ← map_mul, he, he, he, map_mul]
  exact ⟨AlgHom.ofLinearMap f h1 hm, he⟩

include hz in
/-- If every bounded matrix representation over the quotient field has vanishing
trace on a finite linear combination from an integral form, the same holds over
the factors on a set belonging to the ultrafilter. -/
theorem eventually_matrix_trace_eq_zero {d : ℕ} (b : Basis J ℤ R) (v : Basis J L A)
    (j : R →+* A) (hj : ∀ i, j (b i) = v i)
    (D : ι → Type*) [∀ i, Ring (D i)] [∀ i, Algebra (K i) (D i)]
    (k : ∀ i, R →+* D i) (s : Finset J) (c : J → ∀ i, K i)
    (h : ∀ m ≤ d, ∀ φ : A →ₐ[L] Matrix (Fin m) (Fin m) L,
      (φ (∑ t ∈ s, q (c t) • v t)).trace = 0) :
    ∀ᶠ i in u, ∀ m ≤ d, ∀ ψ : D i →ₐ[K i] Matrix (Fin m) (Fin m) (K i),
      (ψ (∑ t ∈ s, c t i • k i (b t))).trace = 0 := by
  apply (eventually_all_finite (Set.finite_Iic d)).mpr
  intro m hm
  have ht (φ : R →+* Matrix (Fin m) (Fin m) L) :
      ∑ t ∈ s, q (c t) * (φ (b t)).trace = 0 := by
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_integral_basis b v j hj φ
    simpa only [map_sum, map_smul, trace_sum, trace_smul, smul_eq_mul, ← hj, hψ] using h m hm ψ
  filter_upwards [eventually_trace_sum_eq_zero q hz s b c ht] with i hi
  intro ψ
  simp only [map_sum, map_smul, trace_sum, trace_smul, smul_eq_mul]
  exact hi (ψ.toRingHom.comp (k i))

end Langlands
