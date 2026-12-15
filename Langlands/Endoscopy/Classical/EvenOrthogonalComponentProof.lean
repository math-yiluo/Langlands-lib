import Langlands.Endoscopy.Classical.EvenOrthogonalStatement
import Langlands.LinearAlgebra.EpsilonHermitian.Determinant
import Mathlib.Tactic.NormNum

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal

variable {F : Type*} [Field F] {m : ℕ} {d : Fˣ}

theorem matrix_det (g : full m d) : (matrix g).det = (det m d g).val := by
  rw [matrix, LinearMap.det_toMatrix']
  exact (LinearEquiv.coe_det g.val).symm

theorem det_epsilon (m : ℕ) (d : Fˣ) : det m d (epsilon m d) = -1 := by
  have h : matrix (epsilon m d) = Matrix.diagonal
      (fun i : Index m => if i = .inr none then (-1 : F) else 1) := by
    ext i j
    rw [matrix, LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change reflect m F (Pi.single j 1) i = _
    by_cases hij : i = j <;> simp [reflect, hij]
  apply Units.ext
  rw [← matrix_det, h, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

theorem epsilon_sq (m : ℕ) (d : Fˣ) : epsilon m d ^ 2 = 1 := by
  rw [sq]
  exact Subtype.ext (LinearEquiv.ext (reflect m F).left_inv)

variable [CharZero F]

private theorem pairing_nondegenerate (m : ℕ) (d : Fˣ) : (form m d).Nondegenerate := by
  intro v hv
  change ∀ w, pairing m d v w = 0 at hv
  funext i
  rcases i with (_ | i) | (_ | i)
  · simpa [pairing, Pi.single_apply] using hv (Pi.single (.inl none) 1)
  · simpa [pairing, Pi.single_apply] using hv (Pi.single (.inr (some i)) 1)
  · simpa [pairing, Pi.single_apply] using hv (Pi.single (.inr none) 1)
  · simpa [pairing, Pi.single_apply] using hv (Pi.single (.inl (some i)) 1)

theorem det_eq_one_or_neg_one (g : full m d) :
    (det m d g).val = 1 ∨ (det m d g).val = -1 := by
  let b := Pi.basisFun F (Index m)
  have hG : (form m d).gramMatrix (b.map g.val) = (form m d).gramMatrix b := by
    ext i j
    exact g.property (b i) (b j)
  have hM : b.toMatrix (b.map g.val) = LinearMap.toMatrix b b g.val.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.map_apply, LinearMap.toMatrix_apply]
    rfl
  have h := (form m d).det_gramMatrix_eq b (b.map g.val)
  rw [hG, hM, LinearMap.det_toMatrix, RingInvo.conj_id_apply] at h
  apply sq_eq_one_iff.mp
  apply mul_right_cancel₀ ((form m d).det_gramMatrix_ne_zero (pairing_nondegenerate m d) b)
  rw [one_mul, sq, ← matrix_det, matrix, LinearMap.det_toMatrix']
  exact h.symm

omit [CharZero F] in
theorem mem_special_iff (g : full m d) : g ∈ special m d ↔ (matrix g).det = 1 := by
  rw [matrix_det, special, MonoidHom.mem_ker]
  exact Units.val_inj.symm

theorem notMem_special_iff (g : full m d) : g ∉ special m d ↔ (matrix g).det = -1 := by
  rw [mem_special_iff, matrix_det]
  exact ⟨(det_eq_one_or_neg_one g).resolve_left, fun h => by rw [h]; norm_num⟩

omit [CharZero F] in
theorem det_neg_one_iff (g : full m d) :
    (matrix g).det = -1 ↔ ∃ h : special m d, g = h.val * epsilon m d := by
  rw [matrix_det]
  constructor
  · intro hg
    have hm : g * epsilon m d ∈ special m d := by
      rw [special, MonoidHom.mem_ker, map_mul, det_epsilon, show det m d g = -1 from Units.ext hg]
      simp
    refine ⟨⟨_, hm⟩, ?_⟩
    change g = g * epsilon m d * epsilon m d
    rw [mul_assoc, ← sq, epsilon_sq, mul_one]
  · rintro ⟨h, rfl⟩
    rw [map_mul, det_epsilon, show det m d h.val = 1 from h.property, one_mul]
    rfl

omit [CharZero F] in
theorem det_assemble (z : special m d ⋊[action m d] ℤˣ) :
    (det m d (assemble m d z)).val = ((z.right : ℤ) : F) := by
  change (det m d (z.left.val * component m d z.right)).val = _
  rw [map_mul, show det m d z.left.val = 1 from z.left.property, one_mul]
  rcases Int.units_eq_one_or z.right with h | h <;> simp [h, component, det_epsilon]

theorem assemble_bijective (m : ℕ) (d : Fˣ) : Function.Bijective (assemble m d) := by
  constructor
  · intro x y h
    have hr : x.right = y.right := by
      apply Units.ext
      apply Int.cast_injective (α := F)
      rw [← det_assemble, ← det_assemble, h]
    refine SemidirectProduct.ext (Subtype.ext ?_) hr
    change x.left.val * component m d x.right = y.left.val * component m d y.right at h
    rw [hr] at h
    exact mul_right_cancel h
  · intro g
    by_cases hg : g ∈ special m d
    · refine ⟨⟨⟨g, hg⟩, 1⟩, ?_⟩
      change g * component m d 1 = g
      rw [map_one, mul_one]
    · obtain ⟨h, he⟩ := (det_neg_one_iff g).mp ((notMem_special_iff g).mp hg)
      refine ⟨⟨h, -1⟩, ?_⟩
      change h.val * component m d (-1) = g
      simpa [component] using he.symm

omit [CharZero F] in
theorem action_neg_one (g : special m d) :
    (action m d (-1) g).val = epsilon m d * g.val * (epsilon m d)⁻¹ := by
  change component m d (-1) * g.val * (component m d (-1))⁻¹ = _
  simp [component]

/-- The determinant fibres and the splitting by the middle-plane reflection. -/
theorem component_decomposition : ComponentStatement := by
  intro F _ _ m d
  exact ⟨det_epsilon m d, epsilon_sq m d,
    fun g => ⟨matrix_det g, mem_special_iff g, notMem_special_iff g, det_neg_one_iff g⟩,
    assemble_bijective m d, action_neg_one⟩

end Langlands.Endoscopy.EvenOrthogonal
