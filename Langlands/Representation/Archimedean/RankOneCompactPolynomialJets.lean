import Langlands.Representation.Archimedean.ComplexJacquetTorus
import Langlands.Representation.Archimedean.RankOneProjectiveAction
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Compact derivatives of the rank-one polynomial model -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.RankOneQuadric

open MvPolynomial
open scoped Matrix

variable {n : ℕ}

local notation "J" => Fin n
local notation "K" => Matrix.unitaryGroup J ℂ
local notation "P" => MvPolynomial (J ⊕ J) ℂ

/-- The entries of row `o` of a unitary matrix and their conjugates,
with the conjugate entries in the left summand. -/
def compactOrbitCoordinates (o : J) (k : K) : J ⊕ J → ℂ :=
  Sum.elim (fun i => (star (k : Matrix J J ℂ)) i o) (fun i => (k : Matrix J J ℂ) o i)

theorem compactOrbitCoordinates_one (o : J) :
    compactOrbitCoordinates o (1 : K) =
      Sum.elim (Pi.single o (1 : ℂ)) (Pi.single o (1 : ℂ)) := by
  funext i
  cases i <;> simp [compactOrbitCoordinates, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem continuous_compactOrbitCoordinates (o : J) (i : J ⊕ J) :
    Continuous fun k : K => compactOrbitCoordinates o k i := by
  have h : Continuous (fun k : K => (k : Matrix J J ℂ)) := continuous_subtype_val
  cases i with
  | inl i => exact (continuous_star.comp h).matrix_elem i o
  | inr i => exact h.matrix_elem o i

private theorem hasDerivAt_aeval_of_derivation {A : Type*} (p : MvPolynomial A ℂ)
    {x : ℝ → A → ℂ} {t₀ : ℝ} (D : Derivation ℂ (MvPolynomial A ℂ) (MvPolynomial A ℂ))
    (h : ∀ i, HasDerivAt (fun t => x t i) (aeval (x t₀) (D (X i))) t₀) :
    HasDerivAt (fun t => aeval (x t) p) (aeval (x t₀) (D p)) t₀ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : ∀ t : ℝ, aeval (x t) (C c) = c := fun t => by
      rw [aeval_C, Algebra.algebraMap_self_apply]
    have hD : D (C c) = 0 := by simp
    simpa only [hC, hD, map_zero] using hasDerivAt_const t₀ c
  | add p q hp hq =>
    have hfun : (fun t => aeval (x t) (p + q)) =
        (fun t => aeval (x t) p) + (fun t => aeval (x t) q) :=
      funext fun t => map_add (aeval (x t)) p q
    rw [hfun, map_add, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h' : HasDerivAt (fun t => aeval (x t) (X i : MvPolynomial A ℂ))
        (aeval (x t₀) (D (X i))) t₀ := by
      simpa only [aeval_X] using h i
    have hfun : (fun t => aeval (x t) (p * X i)) =
        (fun t => aeval (x t) p) * (fun t => aeval (x t) (X i : MvPolynomial A ℂ)) :=
      funext fun t => map_mul (aeval (x t)) p (X i)
    rw [hfun]
    simpa only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_comm, add_comm] using hp.mul h'

private theorem hasDerivAt_compactOrbitCoordinates (o : J) (k : K)
    (γ : ℝ → K) (Y : Matrix J J ℂ) (hY : star Y = -Y)
    (hγ : ∀ i j, HasDerivAt (fun t => (γ t : Matrix J J ℂ) i j) (Y i j) 0)
    (i : J ⊕ J) :
    HasDerivAt (fun t => compactOrbitCoordinates o (k * γ t) i)
      (aeval (compactOrbitCoordinates o k) (compactCoordinateChange Y i)) 0 := by
  cases i with
  | inl i =>
    have hstar (i j : J) : HasDerivAt
        (fun t => (star (γ t : Matrix J J ℂ)) i j) ((star Y) i j) 0 := (hγ j i).star
    have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset J)) (fun j _ =>
      (hstar i j).mul_const (star (k : Matrix J J ℂ) j o))
    have hf : (fun t => compactOrbitCoordinates o (k * γ t) (Sum.inl i)) =
        fun t => ∑ j : J, star (γ t : Matrix J J ℂ) i j * star (k : Matrix J J ℂ) j o := by
      funext t
      change (star ((k : Matrix J J ℂ) * (γ t : Matrix J J ℂ))) i o = _
      rw [star_mul, Matrix.mul_apply]
    rw [hf]
    simpa only [hY, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, compactCoordinateChange,
      map_neg, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply, aeval_X,
      compactOrbitCoordinates, Sum.elim_inl] using hd
  | inr i =>
    have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset J)) (fun j _ =>
      (hγ j i).const_mul ((k : Matrix J J ℂ) o j))
    have hf : (fun t => compactOrbitCoordinates o (k * γ t) (Sum.inr i)) =
        fun t => ∑ j : J, (k : Matrix J J ℂ) o j * (γ t : Matrix J J ℂ) j i := rfl
    rw [hf]
    simpa only [compactCoordinateChange, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply,
      aeval_X, mul_comm, compactOrbitCoordinates, Sum.elim_inr] using hd

/-- Differentiating a compact orbit polynomial gives evaluation of the
positive-block infinitesimal action. -/
theorem hasDerivAt_aeval_compactOrbit (o : J) (k : K) (γ : ℝ → K)
    (Y : Matrix J J ℂ) (hY : star Y = -Y) (hγ0 : γ 0 = 1)
    (hγ : ∀ i j, HasDerivAt (fun t => (γ t : Matrix J J ℂ) i j) (Y i j) 0)
    (parameter : Bool → ℂ) (p : P) :
    HasDerivAt (fun t => aeval (compactOrbitCoordinates o (k * γ t)) p)
      (aeval (compactOrbitCoordinates o k) (projectiveLie parameter (projectiveCompactBlock Y) p)) 0 := by
  rw [projectiveLie_compactBlock_apply]
  let D := mkDerivation ℂ (compactCoordinateChange Y)
  have h (i : J ⊕ J) : HasDerivAt (fun t => compactOrbitCoordinates o (k * γ t) i)
      (aeval (compactOrbitCoordinates o (k * γ 0)) (D (X i))) 0 := by
    rw [hγ0, mul_one]
    exact (by simpa only [D, mkDerivation_X] using
      hasDerivAt_compactOrbitCoordinates o k γ Y hY hγ i)
  simpa only [hγ0, mul_one] using hasDerivAt_aeval_of_derivation p D h

end Langlands.Archimedean.RankOneQuadric
