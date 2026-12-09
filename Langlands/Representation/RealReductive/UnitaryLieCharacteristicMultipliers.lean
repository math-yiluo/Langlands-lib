import Langlands.Representation.RealReductive.UnitaryLieQuadraticIntertwining
import Langlands.Representation.RealReductive.UnitaryBlockCartanPolynomials
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Characteristic-coefficient multipliers for unitary Lie orbital integrals

Each coefficient of the characteristic polynomial of an imaginary diagonal
extends to a smooth conjugation-invariant polynomial on ambient matrices,
using multiplication by `-I` before taking the characteristic polynomial.
-/

open Function MeasureTheory Set
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Tests" => 𝓓((⊤ : TopologicalSpace.Opens A), ℂ)

/-- A characteristic coefficient in a single factor, with the imaginary
diagonal identified with the real angle coordinates by multiplication by `-I`. -/
def unitaryLieCharpolyCoeff (i : ι) (k : ℕ) (X : A) : ℂ :=
  ((-Complex.I : ℂ) • X i).charpoly.coeff k

private theorem contDiff_complexPolynomial_eval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) :
    ContDiff ℝ ∞ (fun x : σ → ℂ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : σ → ℂ => c))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP =>
    simpa only [map_mul, MvPolynomial.eval_X] using hP.mul (contDiff_apply ℝ (fun _ : σ => ℂ) j)

theorem contDiff_unitaryLieCharpolyCoeff (i : ι) (k : ℕ) :
    ContDiff ℝ ∞ (unitaryLieCharpolyCoeff (n := n) i k) := by
  let e : A →L[ℝ] (Fin n × Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ab => -Complex.I * X i ab.1 ab.2
        map_add' := fun X Y => by funext ab; simp [mul_add]
        map_smul' := fun c X => by funext ab; simp [Complex.real_smul, mul_left_comm] }
  let P := MvPolynomial.map (Int.castRingHom ℂ) ((Matrix.charpoly.univ ℤ (Fin n)).coeff k)
  have he : unitaryLieCharpolyCoeff i k = (fun x => MvPolynomial.eval x P) ∘ e := by
    funext X
    dsimp only [unitaryLieCharpolyCoeff, comp_apply, P]
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  rw [he]
  exact (contDiff_complexPolynomial_eval P).comp e.contDiff

theorem unitaryLieCharpolyCoeff_conj (i : ι) (k : ℕ) (g : G) (X : A) :
    unitaryLieCharpolyCoeff i k (unitaryLieMatrixConjugation g X) = unitaryLieCharpolyCoeff i k X := by
  let u : Aˣ := g.val
  let a := (u : A) i
  let b := ((u⁻¹ : Aˣ) : A) i
  have hab : a * b = 1 := congrArg (fun Y : A => Y i) (Units.mul_inv u)
  change ((-Complex.I : ℂ) • (b * X i * a)).charpoly.coeff k =
    ((-Complex.I : ℂ) • X i).charpoly.coeff k
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.charpoly_mul_comm, ← mul_assoc, hab, one_mul]

omit [Fintype ι] in
private theorem neg_I_smul_torusAngleMap (θ : Angles) (i : ι) :
    (-Complex.I : ℂ) • torusAngleMap ι n θ i =
      Matrix.diagonal fun a => (θ (i, a) : ℂ) := by
  rw [torusAngleMap_apply, ← Matrix.diagonal_smul]
  congr 1
  funext a
  change -Complex.I * ((θ (i, a) : ℂ) * Complex.I) = _
  rw [mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]

omit [Fintype ι] in
/-- The multiplier on the imaginary diagonal is the evaluation of
the corresponding formal Cartan characteristic coefficient. -/
theorem unitaryLieCharpolyCoeff_torusAngleMap (i : ι) (k : ℕ) (θ : Angles) :
    unitaryLieCharpolyCoeff i k (torusAngleMap ι n θ) =
      MvPolynomial.eval (fun v => (θ (v.1, v.2) : ℂ))
        ((unitaryBlockCartanCharpoly ℂ (fun _ : ι => n) i).coeff k) := by
  rw [unitaryLieCharpolyCoeff, neg_I_smul_torusAngleMap]
  have he := map_unitaryBlockCartanCharpoly_eval ℂ (fun _ : ι => n)
    (fun v => (θ (v.1, v.2) : ℂ)) i
  rw [← he, Polynomial.coeff_map]

omit [Fintype ι] in
/-- Each Cartan characteristic coefficient is a sum of squarefree
coordinate monomials with the common sign of its degree. -/
theorem unitaryBlockCartanCharpoly_coeff_eq_powerset (i : ι) (k : ℕ) (hk : k ≤ n) :
    (unitaryBlockCartanCharpoly ℂ (fun _ : ι => n) i).coeff k =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
        ∏ a ∈ S, -MvPolynomial.X (⟨i, a⟩ : Sigma fun _ : ι => Fin n) := by
  have h := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n))
    (fun a => (-MvPolynomial.X (⟨i, a⟩ : Sigma fun _ : ι => Fin n) :
      MvPolynomial (Sigma fun _ : ι => Fin n) ℂ)) (k := k) (by simpa using hk)
  simpa only [sub_eq_add_neg, map_neg, Finset.card_univ, Fintype.card_fin,
    unitaryBlockCartanCharpoly] using h

/-- Multiplication of an ambient test by a characteristic coefficient. -/
def unitaryLieCharpolyMultiplierTest (i : ι) (k : ℕ) (F : Tests) : Tests := by
  have hS : HasCompactSupport F.toFun := F.hasCompactSupport
  exact ⟨unitaryLieCharpolyCoeff i k * F.toFun, (contDiff_unitaryLieCharpolyCoeff i k).mul F.contDiff,
    hS.mul_left, subset_univ _⟩

/-- Multiplying an ambient test by a characteristic coefficient
multiplies the weighted orbital integral by its value on the diagonal. -/
theorem unitaryWeightedLieOrbital_charpolyMultiplierTest
    (μ : Measure G) (i : ι) (k : ℕ) (F : Tests) (θ : Angles) :
    unitaryWeightedLieOrbital μ (unitaryLieCharpolyMultiplierTest i k F).toFun θ =
      unitaryLieCharpolyCoeff i k (torusAngleMap ι n θ) * unitaryWeightedLieOrbital μ F.toFun θ := by
  let D := torusAngleMap ι n θ
  let q := unitaryLieCharpolyCoeff i k D
  let L : G → A →L[ℝ] A := unitaryLieMatrixConjugation
  let V := unitaryLieVandermonde θ
  have h : (∫ g, unitaryLieCharpolyCoeff i k (L g D) * F.toFun (L g D) ∂μ) =
      q * ∫ g, F.toFun (L g D) ∂μ := by
    simp only [L, unitaryLieCharpolyCoeff_conj]
    exact integral_const_mul q _
  change V * (∫ g, unitaryLieCharpolyCoeff i k (L g D) * F.toFun (L g D) ∂μ) =
    q * (V * ∫ g, F.toFun (L g D) ∂μ)
  rw [h, mul_left_comm]

end

end Langlands.RealReductive
