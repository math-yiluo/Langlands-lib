import Langlands.Endoscopy.Weighted.TransverseGrid

/-! # Polynomial families affine in the parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MvPolynomial

/-- An affine family in `ι` parameters with polynomial coefficients in `ξ`. -/
structure AffineFamily (τ ξ ι K : Type*) [Field K] where
  base : τ → MvPolynomial ξ K
  coeff : τ → ι → MvPolynomial ξ K

namespace AffineFamily

variable {τ ξ ι K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (A : AffineFamily τ ξ ι K)

/-- Double the parameters by adjoining copies of the columns times a coordinate. -/
def double (a : ξ) : AffineFamily τ ξ (ι ⊕ ι) K where
  base := A.base
  coeff i := Sum.elim (A.coeff i) fun j => X a * A.coeff i j

/-- Bounds on the coefficients before the parameters are inserted. -/
def Bounded (d : ℕ) : Prop :=
  (∀ i, (A.base i).totalDegree ≤ d) ∧ (∀ i j, (A.coeff i j).totalDegree ≤ d)

variable {A} {d : ℕ}

theorem Bounded.double (h : A.Bounded d) (a : ξ) : (A.double a).Bounded (d + 1) := by
  refine ⟨fun i => (h.1 i).trans (Nat.le_succ d), ?_⟩
  rintro i (j | j)
  · exact (h.2 i j).trans (Nat.le_succ d)
  · apply (totalDegree_mul (X a) (A.coeff i j)).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right (h.2 i j) _

variable (A) [Fintype ι]

/-- Regard the parameters as additional indeterminates. -/
def polynomial (i : τ) : MvPolynomial (ξ ⊕ ι) K :=
  rename Sum.inl (A.base i) + ∑ j, rename Sum.inl (A.coeff i j) * X (Sum.inr j)

theorem eval_polynomial (z : ξ → Ω) (y : ι → Ω) (i : τ) :
    aeval (Sum.elim z y) (A.polynomial i) =
      aeval z (A.base i) + ∑ j, aeval z (A.coeff i j) * y j := by
  simp only [polynomial, map_add, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inr]
  rfl

theorem Bounded.polynomial {A : AffineFamily τ ξ ι K} (h : A.Bounded d) (i : τ) :
    (A.polynomial i).totalDegree ≤ d + 1 := by
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_rename_le _ _).trans ((h.1 i).trans (Nat.le_succ d))) ?_
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_rename_le _ _).trans (h.2 i j)) (totalDegree_X _).le)

variable {k : Type*} [Field k] [Algebra k K] [Algebra k Ω] [IsScalarTower k K Ω]
    [Algebra.IsAlgebraic k K]

theorem algebraic_eval {s : Set Ω} {z : ξ → Ω}
    (hz : ∀ i, IsAlgebraic (Algebra.adjoin k s) (z i)) (p : MvPolynomial ξ K) :
    IsAlgebraic (Algebra.adjoin k s) (aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact IsAlgebraic.extendScalars (algebraMap k (Algebra.adjoin k s)).injective
      ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap (A := Ω))
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hz i)

theorem generic {s : Set Ω} {z : ξ → Ω} (hz : ∀ i, IsAlgebraic (Algebra.adjoin k s) (z i))
    (hr : LinearIndependent Ω (fun i j => aeval z (A.coeff i j))) (y : ι → Ω) :
    GenericAffine k s y (fun i => aeval (Sum.elim z y) (A.polynomial i)) :=
  ⟨fun i => aeval z (A.base i), _, hr, fun _ => algebraic_eval hz _,
    fun _ _ => algebraic_eval hz _, A.eval_polynomial z y⟩

variable [Fintype ξ] (v : ξ → MvPolynomial ξ K)

/-- Differentiate a coefficient along the chosen polynomial vector field. -/
def along (p : MvPolynomial ξ K) := ∑ i, pderiv i p * v i

theorem along_X_mul (a : ξ) (p : MvPolynomial ξ K) :
    along v (X a * p) = v a * p + X a * along v p := by
  classical
  simp only [along, pderiv_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_eq_single a]
  · rw [pderiv_X_self, one_mul, mul_comm]
  · intro i _ hi
    rw [pderiv_X_of_ne hi.symm, zero_mul]
  · simp

theorem degree_along {e : ℕ} (hv : ∀ i, (v i).totalDegree ≤ e) (p : MvPolynomial ξ K) :
    (along v p).totalDegree ≤ p.totalDegree + e := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (PolynomialJet.degree_partial p i) (hv i))

/-- The family of directional derivatives, holding the parameters constant. -/
def velocity : AffineFamily τ ξ ι K where
  base i := along v (A.base i)
  coeff i j := along v (A.coeff i j)

/-- Values and directional derivatives in one family of polynomials. -/
def jet : PolynomialJet τ (ξ ⊕ ι) K where
  value := A.polynomial
  velocity := (A.velocity v).polynomial

theorem Bounded.jet {A : AffineFamily τ ξ ι K} {e : ℕ} (h : A.Bounded d)
    (hv : ∀ i, (v i).totalDegree ≤ e) : (A.jet v).Bounded (d + e + 1) := by
  have hg : (A.velocity v).Bounded (d + e) :=
    ⟨fun i => (degree_along v hv _).trans (Nat.add_le_add_right (h.1 i) _),
      fun i j => (degree_along v hv _).trans (Nat.add_le_add_right (h.2 i j) _)⟩
  exact ⟨fun i => (h.polynomial i).trans (by omega), hg.polynomial⟩

end AffineFamily
end Langlands.Endoscopy.Weighted
