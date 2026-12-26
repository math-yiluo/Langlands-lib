import Langlands.GroupScheme.Lie.BilinearFormExtension
import Langlands.LinearAlgebra.RationalNondegenerateMatrix

/-! # Rational invariant forms from forms over an extension field

Let `G` be an affine group scheme locally of finite type over an infinite field `k`, and `L / k` a
field extension. A nondegenerate bilinear form `D` on the Lie algebra of `G` over `L` whose values
on vectors coming from `k` satisfy a family of affine linear conditions with coefficients in `k`
gives a nondegenerate bilinear form over `k` satisfying the same conditions
(`exists_form_of_extension`). In particular, a symmetric nondegenerate form over `L` that is
invariant under the adjoint action of the rational points gives a symmetric nondegenerate invariant
form over `k` with prescribed rational values (`exists_invariant_form_of_extension`). -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Lie

/-- A bilinear form in terms of the coordinates of its arguments and its Gram matrix. -/
theorem bilinForm_apply_eq_sum {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (D : LinearMap.BilinForm R M) (x y : M) :
    D x y = ∑ p, ∑ q, b.repr x p * b.repr y q * LinearMap.BilinForm.toMatrix b D p q := by
  conv_lhs => rw [← Matrix.toBilin_toMatrix b D, Matrix.toBilin_apply]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- A bilinear form given by a matrix satisfies an affine linear condition whose expression in
coordinates holds. -/
theorem toBilin_eq_add_of_sum {R M ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (A : Matrix ι ι R) (u v u' v' : M) (r : R)
    (h : ∑ p, ∑ q, (b.repr u p * b.repr v q - b.repr u' p * b.repr v' q) * A p q = r) :
    Matrix.toBilin b A u v = Matrix.toBilin b A u' v' + r := by
  rw [← sub_eq_iff_eq_add', Matrix.toBilin_apply, Matrix.toBilin_apply, ← h,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A nondegenerate form on the Lie algebra over an extension field, whose values on vectors
coming from an infinite field `k` satisfy affine linear conditions over `k`, yields a nondegenerate
form over `k` satisfying the same conditions. -/
theorem exists_form_of_extension [Infinite k] (L : Type u) [Field L] [Algebra k L]
    (D : LinearMap.BilinForm L (Additive (lieKernel G L))) (hD : D.Nondegenerate)
    {ι : Type*} (x y x' y' : ι → Additive (lieKernel G k)) (r : ι → k)
    (h : ∀ i, D (lieKernelMapLinear G (Algebra.ofId k L) (x i))
        (lieKernelMapLinear G (Algebra.ofId k L) (y i)) =
      D (lieKernelMapLinear G (Algebra.ofId k L) (x' i))
        (lieKernelMapLinear G (Algebra.ofId k L) (y' i)) + algebraMap k L (r i)) :
    ∃ B : LinearMap.BilinForm k (Additive (lieKernel G k)), B.Nondegenerate ∧
      ∀ i, B (x i) (y i) = B (x' i) (y' i) + r i := by
  classical
  let b := lieCoordinateBasis G k
  let bL := lieCoordinateBasis G L
  have hrepr : ∀ (u : Additive (lieKernel G k)) p,
      bL.repr (lieKernelMapLinear G (Algebra.ofId k L) u) p = algebraMap k L (b.repr u p) :=
    fun u p => by rw [lieCoordinateBasis_repr_map, Algebra.ofId_apply]
  let c : ι → _ → _ → k := fun i p q =>
    b.repr (x i) p * b.repr (y i) q - b.repr (x' i) p * b.repr (y' i) q
  have hdet : (LinearMap.BilinForm.toMatrix bL D).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bL).mp hD
  have hc : ∀ i, ∑ p, ∑ q, algebraMap k L (c i p q) * LinearMap.BilinForm.toMatrix bL D p q =
      algebraMap k L (r i) := by
    intro i
    have hi := h i
    rw [bilinForm_apply_eq_sum bL D, bilinForm_apply_eq_sum bL D (lieKernelMapLinear _ _ (x' i))]
      at hi
    simp only [hrepr] at hi
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [c, map_sub, map_mul]
    ring
  obtain ⟨A, hA, hAc⟩ :=
    Langlands.LinearAlgebra.RationalNondegenerateMatrix.exists_det_ne_zero c r
      (LinearMap.BilinForm.toMatrix bL D) hdet hc
  refine ⟨Matrix.toBilin b A, ?_, fun i => ?_⟩
  · rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b, LinearMap.BilinForm.toMatrix_toBilin]
    exact hA
  · exact toBilin_eq_add_of_sum b A _ _ _ _ _ (hAc i)

/-- A symmetric nondegenerate form on the Lie algebra over an extension field, invariant under the
adjoint action of the rational points of `G` and taking prescribed values in an infinite field
`k` on prescribed pairs of vectors coming from `k`, yields a symmetric nondegenerate invariant form
over `k` taking the same values. -/
theorem exists_invariant_form_of_extension [Infinite k] (L : Type u) [Field L] [Algebra k L]
    (D : LinearMap.BilinForm L (Additive (lieKernel G L))) (hD : D.Nondegenerate)
    (hsymm : D.IsSymm)
    (hinv : ∀ (g : Lie.AffinePoints G k) (x y : Additive (lieKernel G L)),
      D (adjoint G L (Lie.affineMap G (Algebra.ofId k L) g) x)
        (adjoint G L (Lie.affineMap G (Algebra.ofId k L) g) y) = D x y)
    {ι : Type*} (x y : ι → Additive (lieKernel G k)) (r : ι → k)
    (h : ∀ i, D (lieKernelMapLinear G (Algebra.ofId k L) (x i))
        (lieKernelMapLinear G (Algebra.ofId k L) (y i)) = algebraMap k L (r i)) :
    ∃ B : LinearMap.BilinForm k (Additive (lieKernel G k)), B.IsSymm ∧ B.Nondegenerate ∧
      (∀ (g : Lie.AffinePoints G k) (x y : Additive (lieKernel G k)),
        B (adjoint G k g x) (adjoint G k g y) = B x y) ∧
      ∀ i, B (x i) (y i) = r i := by
  let V := Additive (lieKernel G k)
  let I := ι ⊕ (V × V) ⊕ (Lie.AffinePoints G k × V × V)
  let x₁ : I → V := fun j => match j with
    | .inl i => x i
    | .inr (.inl (u, _)) => u
    | .inr (.inr (g, u, _)) => adjoint G k g u
  let y₁ : I → V := fun j => match j with
    | .inl i => y i
    | .inr (.inl (_, v)) => v
    | .inr (.inr (g, _, v)) => adjoint G k g v
  let x₂ : I → V := fun j => match j with
    | .inl _ => 0
    | .inr (.inl (_, v)) => v
    | .inr (.inr (_, u, _)) => u
  let y₂ : I → V := fun j => match j with
    | .inl _ => 0
    | .inr (.inl (u, _)) => u
    | .inr (.inr (_, _, v)) => v
  let r₁ : I → k := fun j => match j with
    | .inl i => r i
    | .inr _ => 0
  obtain ⟨B, hBnd, hB⟩ := exists_form_of_extension L D hD x₁ y₁ x₂ y₂ r₁ (by
    rintro (i | ⟨u, v⟩ | ⟨g, u, v⟩)
    · simp only [x₁, y₁, x₂, y₂, r₁, LinearMap.map_zero, zero_add]
      exact h i
    · simp only [x₁, y₁, x₂, y₂, r₁, map_zero, add_zero]
      exact (hsymm.eq _ _).symm
    · simp only [x₁, y₁, x₂, y₂, r₁, map_zero, add_zero]
      rw [adjoint_naturality, adjoint_naturality, hinv])
  refine ⟨B, ⟨fun u v => ?_⟩, hBnd, fun g u v => ?_, fun i => ?_⟩
  · have := hB (.inr (.inl (u, v)))
    simp only [x₁, y₁, x₂, y₂, r₁, add_zero] at this
    exact this
  · have := hB (.inr (.inr (g, u, v)))
    simp only [x₁, y₁, x₂, y₂, r₁, add_zero] at this
    exact this
  · have := hB (.inl i)
    simp only [x₁, y₁, x₂, y₂, r₁, LinearMap.map_zero, zero_add] at this
    exact this

end Langlands.GroupScheme.Lie
