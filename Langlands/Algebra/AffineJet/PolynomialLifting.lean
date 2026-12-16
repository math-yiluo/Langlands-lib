import Langlands.Algebra.AffineJet
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Order

/-! # Jacobians, lifting and jet fibres of polynomial maps over power series -/

noncomputable section

namespace Langlands.AffineJet

variable {k I J : Type*}

/-- The Jacobian matrix of a family of polynomials. Its row of index `i` is the gradient
of `f i`: the entry `(i, j)` is the partial derivative of `f i` in the variable `j`. -/
def jacobian {R : Type*} [CommSemiring R] (f : I → MvPolynomial J R) :
    Matrix I J (MvPolynomial J R) :=
  Matrix.of fun i j => MvPolynomial.pderiv j (f i)

/-- The Jacobian matrix evaluated at an arc. -/
def jacobianAt [CommRing k] (f : I → MvPolynomial J (PowerSeries k))
    (x : J → PowerSeries k) : Matrix I J (PowerSeries k) :=
  (jacobian f).map (MvPolynomial.eval x)

/-- The order of the Jacobian determinant at an arc. It is `⊤` exactly when the
determinant vanishes. -/
def jacobianOrder [CommRing k] [Fintype J] [DecidableEq J]
    (f : J → MvPolynomial J (PowerSeries k)) (x : J → PowerSeries k) : ℕ∞ :=
  (jacobianAt f x).det.order

/-- The reduction modulo `X ^ N` of multiplication by a matrix of power series, acting on
`N`-jets in coefficient coordinates. -/
def jetLinearMap [CommRing k] [Fintype J] (N : ℕ) (A : Matrix I J (PowerSeries k)) :
    (J × Fin N → k) →ₗ[k] (I × Fin N → k) where
  toFun z := truncate N (A.mulVec (lift z))
  map_add' z w := by
    have h : lift (z + w) = lift z + lift w := by
      funext j
      ext r
      simp only [lift, PowerSeries.coeff_mk, Pi.add_apply, map_add]
      split_ifs <;> simp
    funext ji
    simp [truncate, h, Matrix.mulVec_add]
  map_smul' c z := by
    have h : lift (c • z) = c • lift z := by
      funext j
      ext r
      simp only [lift, PowerSeries.coeff_mk, Pi.smul_apply, PowerSeries.coeff_smul]
      split_ifs <;> simp
    funext ji
    simp [truncate, h, Matrix.mulVec_smul]

/-- **GKM, Lemma 10.2.2, dimension and containment.** For a square matrix of power series
whose determinant has finite order `d`, and `d ≤ N`, the kernel of its reduction modulo
`X ^ N` on `N`-jets has dimension `d`, and its elements have vanishing coefficients in all
degrees below `N - d`. -/
def JetKernelStatement : Prop :=
  ∀ (k J : Type*) [Field k] [Fintype J] [DecidableEq J] (A : Matrix J J (PowerSeries k))
    (d N : ℕ), A.det.order = d → d ≤ N →
    Module.finrank k (LinearMap.ker (jetLinearMap N A)) = d ∧
    ∀ z ∈ LinearMap.ker (jetLinearMap N A), ∀ (j : J) (r : Fin N), r.val < N - d →
      z (j, r) = 0

/-- **First order expansion** (GKM, display (10.3.2)). For an increment divisible by `X ^ M`
in every coordinate, the value at the shifted arc agrees with the value plus the Jacobian
applied to the increment modulo `X ^ (2 * M)`. -/
def FirstOrderStatement : Prop :=
  ∀ (k I J : Type*) [CommRing k] [Fintype J] (f : I → MvPolynomial J (PowerSeries k))
    (x h : J → PowerSeries k) (M : ℕ), (∀ j, PowerSeries.X ^ M ∣ h j) →
    ∀ i, PowerSeries.X ^ (2 * M) ∣
      evalArc f (x + h) i - evalArc f x i - (jacobianAt f x).mulVec h i

/-- **GKM, Lemma 10.3.1.** If the Jacobian determinant at `x` has finite order `d` and
`d < M`, the image of the arcs congruent to `x` modulo `X ^ M` is the translate of
`f x` by the Jacobian image of the arcs divisible by `X ^ M`; it contains every arc
congruent to `f x` modulo `X ^ (M + d)`. -/
def PolynomialLiftingStatement : Prop :=
  ∀ (k J : Type*) [Field k] [Fintype J] [DecidableEq J]
    (f : J → MvPolynomial J (PowerSeries k)) (x : J → PowerSeries k) (d M : ℕ),
    jacobianOrder f x = d → d < M →
    evalArc f '' {x' | ∀ j, PowerSeries.X ^ M ∣ x' j - x j} =
        {y | ∃ h : J → PowerSeries k, (∀ j, PowerSeries.X ^ M ∣ h j) ∧
          y = evalArc f x + (jacobianAt f x).mulVec h} ∧
      {y | ∀ j, PowerSeries.X ^ (M + d) ∣ y j - evalArc f x j} ⊆
        evalArc f '' {x' | ∀ j, PowerSeries.X ^ M ∣ x' j - x j}

/-- **GKM, Proposition 10.4.1.** The image of an `M`-admissible set of arcs on which the
Jacobian order is at most `e` is `N`-admissible whenever `2 * e < N` and `M + e ≤ N`. -/
def ImageAdmissibleStatement : Prop :=
  ∀ (k J : Type*) [Field k] [Fintype J] [DecidableEq J]
    (f : J → MvPolynomial J (PowerSeries k)) (Z : Set (J → PowerSeries k)) (M e N : ℕ),
    Admissible M Z → (∀ z ∈ Z, jacobianOrder f z ≤ e) → 2 * e < N → M + e ≤ N →
    Admissible N (evalArc f '' Z)

/-- The affine subspace of `N`-jets through `truncate N x` whose direction is the kernel of
the reduction modulo `X ^ N` of the Jacobian matrix at `x` (the space `A_x` of GKM, §10.5). -/
def fibreComponent [Field k] [Fintype J] (N : ℕ) (f : J → MvPolynomial J (PowerSeries k))
    (x : J → PowerSeries k) : AffineSubspace k (J × Fin N → k) :=
  AffineSubspace.mk' (truncate N x) (LinearMap.ker (jetLinearMap N (jacobianAt f x)))

/-- **GKM, Lemma 10.5.1, for a set of constant Jacobian order.** Let `2 * e < N` and let `Z`
be an `(N - e)`-admissible set of arcs on which the Jacobian order is `e`. For an arc `y`,
the `N`-jets in the image of `Z` lying over the `N`-jet of `y` form the union, over the arcs
`x ∈ Z` with `f x = y`, of the affine subspaces `fibreComponent N f x`; each of these passes
through the jet of `x` and has dimension `e`. When distinct such arcs `x` have distinct
`(N - e)`-jets, these affine subspaces are pairwise disjoint. -/
def JetFibreStatement : Prop :=
  ∀ (k J : Type*) [Field k] [Fintype J] [DecidableEq J]
    (f : J → MvPolynomial J (PowerSeries k)) (Z : Set (J → PowerSeries k)) (e N : ℕ)
    (y : J → PowerSeries k),
    2 * e < N → Admissible (N - e) Z → (∀ z ∈ Z, jacobianOrder f z = e) →
    {w | w ∈ truncate N '' Z ∧ evalJet N f w = truncate N y} =
        (⋃ x ∈ {x | x ∈ Z ∧ evalArc f x = y}, (fibreComponent N f x : Set (J × Fin N → k))) ∧
      (∀ x ∈ Z, Module.finrank k (fibreComponent N f x).direction = e) ∧
      (Set.InjOn (truncate (N - e)) {x | x ∈ Z ∧ evalArc f x = y} →
        {x | x ∈ Z ∧ evalArc f x = y}.PairwiseDisjoint
          fun x => (fibreComponent N f x : Set (J × Fin N → k)))

end Langlands.AffineJet
