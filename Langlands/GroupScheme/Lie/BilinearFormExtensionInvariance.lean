import Langlands.GroupScheme.Lie.BilinearFormExtension
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Rational.RationalPolynomialVanishing

/-! # Invariance of extended bilinear forms under all points

Let `G` be a connected reductive group over an infinite field `k`, and let `B` be a bilinear form on
its Lie algebra over `k` that is invariant under the adjoint action of the rational points. For
every commutative `k`-algebra `A` and every point `g` of `G` with coefficients in `A`, the extended
form `formExtension B A` is invariant under `adjoint G A g` (`formExtension_adjoint`).

In the coordinate basis, invariance under `g` says that `Mᵀ · Q · M = Q`, where `M` is the matrix of
`g` in the adjoint representation `adjointRepresentation (finiteCoordinates G)` and `Q` is the Gram
matrix of `B`. Each entry of `Mᵀ · Q · M - Q` is the value at `M` of a polynomial with coefficients
in `k` (`invariancePolynomial`). These polynomials vanish at the matrices of the rational points by
the invariance of `B`, hence at the matrices of all points (`eval_eq_zero_of_rational`, which uses
that the rational points of a connected reductive group over an infinite field are Zariski
dense). -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace Langlands.GroupScheme.Lie

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (B : LinearMap.BilinForm k (Additive (lieKernel G k)))

theorem finiteCoordinates_lieCoordinateBasis (A : Type u) [CommRing A] [Algebra k A]
    (i : Fin (Module.finrank k (Additive (lieKernel G k)))) :
    (finiteCoordinates G).equiv (CommAlgCat.of k A) (lieCoordinateBasis G A i) = Pi.single i 1 := by
  rw [lieCoordinateBasis, Module.Basis.coe_ofEquivFun]
  exact LinearEquiv.apply_symm_apply _ _

/-- The values of the extended form on the adjoint images of two coordinate basis vectors, in terms
of the matrix of the point in the adjoint representation. -/
theorem formExtension_adjoint_lieCoordinateBasis (A : Type u) [CommRing A] [Algebra k A]
    (g : Lie.AffinePoints G A) (i j : Fin (Module.finrank k (Additive (lieKernel G k)))) :
    formExtension B A (adjoint G A g (lieCoordinateBasis G A i))
        (adjoint G A g (lieCoordinateBasis G A j)) =
      ∑ a, ∑ b,
        ((adjointRepresentation (finiteCoordinates G)).affineMatrix (CommAlgCat.of k A) g :
          Matrix _ _ A) a i * algebraMap k A (gram B a b) *
        ((adjointRepresentation (finiteCoordinates G)).affineMatrix (CommAlgCat.of k A) g :
          Matrix _ _ A) b j := by
  have hcoord (l : Fin (Module.finrank k (Additive (lieKernel G k))))
      (a : Fin (Module.finrank k (Additive (lieKernel G k)))) :
      (lieCoordinateBasis G A).repr (adjoint G A g (lieCoordinateBasis G A l)) a =
        ((adjointRepresentation (finiteCoordinates G)).affineMatrix (CommAlgCat.of k A) g :
          Matrix _ _ A) a l := by
    rw [lieCoordinateBasis_repr_apply]
    have h := adjointRepresentation_affineAction (finiteCoordinates G) (CommAlgCat.of k A) g
      (lieCoordinateBasis G A l)
    rw [MatrixRepresentation.affineAction_apply, finiteCoordinates_lieCoordinateBasis,
      Matrix.mulVec_single_one] at h
    exact (congrFun h a).symm
  simp only [formExtension, Matrix.toBilin_apply, hcoord, Matrix.map_apply]

/-- Invariance of the extended form under a point is the matrix identity `Mᵀ · Q · M = Q` for the
matrix `M` of the point in the adjoint representation and the Gram matrix `Q` of the form. -/
theorem formExtension_adjoint_iff (A : Type u) [CommRing A] [Algebra k A]
    (g : Lie.AffinePoints G A) :
    (∀ x y : Additive (lieKernel G A),
        formExtension B A (adjoint G A g x) (adjoint G A g y) = formExtension B A x y) ↔
      ∀ i j : Fin (Module.finrank k (Additive (lieKernel G k))),
        ∑ a, ∑ b,
          ((adjointRepresentation (finiteCoordinates G)).affineMatrix (CommAlgCat.of k A) g :
            Matrix _ _ A) a i * algebraMap k A (gram B a b) *
          ((adjointRepresentation (finiteCoordinates G)).affineMatrix (CommAlgCat.of k A) g :
            Matrix _ _ A) b j = algebraMap k A (gram B i j) := by
  constructor
  · intro h i j
    rw [← formExtension_adjoint_lieCoordinateBasis, h, formExtension_lieCoordinateBasis, gram,
      LinearMap.BilinForm.toMatrix_apply]
  · intro h
    let D : LinearMap.BilinForm A (Additive (lieKernel G A)) :=
      (formExtension B A).compl₁₂ (adjoint G A g) (adjoint G A g)
    have hD : D = formExtension B A := by
      refine LinearMap.BilinForm.ext_basis (lieCoordinateBasis G A) fun i j => ?_
      simp only [D, LinearMap.compl₁₂_apply]
      rw [formExtension_adjoint_lieCoordinateBasis, h, formExtension_lieCoordinateBasis, gram,
        LinearMap.BilinForm.toMatrix_apply]
    exact fun x y => LinearMap.congr_fun₂ hD x y

/-- The polynomial in the matrix entries whose value at the matrix `M` of a point is the
`(i, j)` entry of `Mᵀ · Q · M - Q`, for the Gram matrix `Q` of `B`. -/
def invariancePolynomial (i j : Fin (Module.finrank k (Additive (lieKernel G k)))) :
    MvPolynomial (GeneralLinear.Coordinate (Fin (Module.finrank k (Additive (lieKernel G k))))) k :=
  ∑ a, ∑ b, X (.entry a i) * C (gram B a b) * X (.entry b j) - C (gram B i j)

theorem aeval_invariancePolynomial (A : Type u) [CommRing A] [Algebra k A]
    (M : GL (Fin (Module.finrank k (Additive (lieKernel G k)))) A)
    (i j : Fin (Module.finrank k (Additive (lieKernel G k)))) :
    aeval (R := k) (GeneralLinear.values M) (invariancePolynomial B i j) =
      ∑ a, ∑ b, (M : Matrix _ _ A) a i * algebraMap k A (gram B a b) * (M : Matrix _ _ A) b j -
        algebraMap k A (gram B i j) := by
  simp only [invariancePolynomial, map_sub, map_sum, map_mul, aeval_X, aeval_C,
    GeneralLinear.values]

/-- For a connected reductive group over an infinite field, a bilinear form on the Lie algebra that
is invariant under the adjoint action of the rational points extends, over every `k`-algebra `A`,
to a form invariant under the adjoint action of every point with coefficients in `A`. -/
theorem formExtension_adjoint [Infinite k] (hG : IsConnectedReductive G)
    (hB : ∀ (g : Lie.AffinePoints G k) (x y : Additive (lieKernel G k)),
      B (adjoint G k g x) (adjoint G k g y) = B x y)
    (A : Type u) [CommRing A] [Algebra k A] (g : Lie.AffinePoints G A)
    (x y : Additive (lieKernel G A)) :
    formExtension B A (adjoint G A g x) (adjoint G A g y) = formExtension B A x y := by
  revert x y
  rw [formExtension_adjoint_iff]
  intro i j
  have hp (g₀ : G.affinePoints (CommAlgCat.of k k)) :
      eval (GeneralLinear.values
        ((adjointRepresentation (finiteCoordinates G)).affineMatrix (CommAlgCat.of k k) g₀))
        (invariancePolynomial B i j) = 0 := by
    change aeval (R := k) (GeneralLinear.values
      ((adjointRepresentation (finiteCoordinates G)).affineMatrix (CommAlgCat.of k k) g₀))
        (invariancePolynomial B i j) = 0
    rw [aeval_invariancePolynomial, sub_eq_zero]
    have h := (formExtension_adjoint_iff B k g₀).mp
      (by rw [formExtension_self]; exact hB g₀) i j
    exact h
  have h := (adjointRepresentation (finiteCoordinates G)).eval_eq_zero_of_rational hG
    (invariancePolynomial B i j) hp A g
  rw [aeval_invariancePolynomial, sub_eq_zero] at h
  exact h

end Langlands.GroupScheme.Lie
