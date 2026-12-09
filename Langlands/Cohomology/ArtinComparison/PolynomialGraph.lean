import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Maps

/-! # Polynomial equations for lines with polynomial direction -/

noncomputable section

namespace Langlands.Cohomology.ArtinComparison.PolynomialGraph

variable {n l : ℕ}

local notation "A" => MvPolynomial (Fin n) ℂ
local notation "B" => MvPolynomial (Fin (n + l)) ℂ

/-- Substitute the direction `a` times the line parameter for the last `l` coordinates. -/
def graphMap (a : Fin l → A) : B →ₐ[ℂ] Polynomial A :=
  MvPolynomial.aeval (Fin.append (Polynomial.C ∘ MvPolynomial.X)
    (fun j => Polynomial.C (a j) * Polynomial.X))

/-- Extension of polynomials in the first `n` coordinates. -/
abbrev basePolynomial (l : ℕ) : A →ₐ[ℂ] MvPolynomial (Fin (n + l)) ℂ :=
  MvPolynomial.rename (Fin.castAdd l)

/-- The ideal of polynomial equations of the substitution. -/
abbrev graphIdeal (a : Fin l → A) : Ideal B := RingHom.ker (graphMap a)

instance (a : Fin l → A) : (graphIdeal a).IsPrime := RingHom.ker_isPrime (graphMap a)

@[simp] private theorem graphMap_X_left (a : Fin l → A) (i : Fin n) :
    graphMap a (MvPolynomial.X (Fin.castAdd l i)) = Polynomial.C (MvPolynomial.X i) := by
  simp [graphMap]

@[simp] private theorem graphMap_X_right (a : Fin l → A) (j : Fin l) :
    graphMap a (MvPolynomial.X (Fin.natAdd n j)) = Polynomial.C (a j) * Polynomial.X := by
  simp [graphMap]

private theorem graphMap_basePolynomial (a : Fin l → A) (P : A) :
    graphMap a (basePolynomial l P) = Polynomial.C P := by
  have h : (graphMap a).comp (basePolynomial l) = Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [basePolynomial, Polynomial.CAlgHom]
  exact DFunLike.congr_fun h P

theorem basePolynomial_not_mem_graphIdeal (a : Fin l → A) {P : A} (hP : P ≠ 0) :
    basePolynomial l P ∉ graphIdeal a := by
  change graphMap a (basePolynomial l P) ≠ 0
  rw [graphMap_basePolynomial]
  exact Polynomial.C_ne_zero.mpr hP

theorem crossPolynomial_mem_graphIdeal (a : Fin l → A) (i j : Fin l) :
    basePolynomial l (a j) * MvPolynomial.X (Fin.natAdd n i) -
      basePolynomial l (a i) * MvPolynomial.X (Fin.natAdd n j) ∈ graphIdeal a := by
  change graphMap a _ = 0
  simp only [map_sub, map_mul, graphMap_basePolynomial, graphMap_X_right]
  ring

private theorem eval₂_graphMap {S : Type} [CommRing S] [Algebra ℂ S] (a : Fin l → A)
    (φ : A →ₐ[ℂ] S) (t : S) (P : B) :
    (graphMap a P).eval₂ φ.toRingHom t =
      MvPolynomial.aeval (Fin.append (fun i => φ (MvPolynomial.X i)) (fun j => φ (a j) * t)) P := by
  let E := Polynomial.eval₂AlgHom φ t (fun _ => Commute.all _ _)
  have h : E.comp (graphMap a) =
      MvPolynomial.aeval (Fin.append (fun i => φ (MvPolynomial.X i)) (fun j => φ (a j) * t)) := by
    apply MvPolynomial.algHom_ext
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [E]
    · simp [E, Polynomial.eval₂_mul]
  exact DFunLike.congr_fun h P

private theorem graphMap_coeff_zero (a b : Fin l → A) (P : B) :
    (graphMap a P).coeff 0 = (graphMap b P).coeff 0 := by
  have hc (c : Fin l → A) : (graphMap c P).coeff 0 =
      MvPolynomial.aeval (Fin.append MvPolynomial.X (0 : Fin l → A)) P := by
    simpa [Polynomial.eval₂_at_zero, Pi.zero_def] using eval₂_graphMap c (AlgHom.id ℂ A) 0 P
  exact (hc a).trans (hc b).symm

/-- The linear coefficient along the `i`th coordinate direction in the last `l` coordinates. -/
def graphColumn (P : B) (i : Fin l) : A :=
  (graphMap (fun j => if j = i then 1 else 0) P).coeff 1

/-- The coefficient of the line parameter in degree one gives a linear relation in the direction
components for every polynomial in the substitution kernel. -/
theorem graphMap_coeff_one (a : Fin l → A) (P : B) :
    (graphMap a P).coeff 1 = ∑ i, a i * graphColumn P i := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [graphColumn, graphMap, IsScalarTower.algebraMap_eq ℂ A (Polynomial A),
      Polynomial.algebraMap_eq]
  | add P Q hP hQ =>
    simp only [graphColumn, map_add, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib] at *
    rw [hP, hQ]
  | mul_X P k hP =>
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [graphColumn, map_mul, graphMap_X_left, Polynomial.coeff_mul_C]
      rw [hP, Finset.sum_mul]
      simp only [mul_assoc, graphColumn]
    · have hcoeff (b : Fin l → A) :
          (graphMap b (P * MvPolynomial.X (Fin.natAdd n j))).coeff 1 =
            (graphMap a P).coeff 0 * b j := by
        rw [map_mul, graphMap_X_right, ← mul_assoc, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C, graphMap_coeff_zero b a]
      simp only [graphColumn, hcoeff, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact mul_comm _ _

theorem aeval_append_zero_of_mem_graphIdeal {a : Fin l → A} {P : B}
    (hP : P ∈ graphIdeal a) (u : Fin n → ℂ) :
    MvPolynomial.aeval (Fin.append u (0 : Fin l → ℂ)) P = 0 := by
  have h := eval₂_graphMap a (MvPolynomial.aeval u) 0 P
  change graphMap a P = 0 at hP
  simpa [hP, Pi.zero_def] using h.symm

/-- Along a vertical coordinate line, the derivative at zero evaluates the corresponding
polynomial linear coefficient. -/
theorem hasDerivAt_graphColumn (u : Fin n → ℂ) (P : B) (i : Fin l) :
    HasDerivAt (fun t : ℂ => MvPolynomial.aeval (Fin.append u (fun j => if j = i then t else 0)) P)
      (MvPolynomial.aeval u (graphColumn P i)) 0 := by
  let b : Fin l → A := fun j => if j = i then 1 else 0
  let p := (graphMap b P).map (MvPolynomial.aeval u).toRingHom
  have hp (t : ℂ) : p.eval t =
      MvPolynomial.aeval (Fin.append u (fun j => if j = i then t else 0)) P := by
    rw [show p.eval t = (graphMap b P).eval₂ (MvPolynomial.aeval u).toRingHom t from
      (Polynomial.eval₂_eq_eval_map _).symm]
    simpa [b, apply_ite] using eval₂_graphMap b (MvPolynomial.aeval u) t P
  have hd : p.derivative.eval 0 = MvPolynomial.aeval u (graphColumn P i) := by
    unfold p
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Polynomial.coeff_map]
    simp [b, graphColumn]
  simpa only [hp, hd] using p.hasDerivAt 0

end Langlands.Cohomology.ArtinComparison.PolynomialGraph
