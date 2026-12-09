import Langlands.Algebra.EnvelopingPiCenter
import Langlands.Representation.Archimedean.Kostant.Center
import Langlands.Representation.Archimedean.MatrixRadialTraceFormula

/-! # The matrix radial trace formula on a product -/

noncomputable section

open Finset
open scoped LieAlgebra.Pi

namespace Langlands.Archimedean

open Langlands.Algebra.LieEnvelopingEquiv (coordinateLieInclusion map_generator)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R] [Algebra ℂ R] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ (J → M)
local notation "E" => Kostant.gen ℂ (fun _ : J => n)
local notation "G" => Kostant.gel ℂ (fun _ : J => n)

private abbrev blockEnv (v : J) : VermaGL.glU n →ₐ[ℂ] U :=
  Langlands.Algebra.LieEnvelopingEquiv.map (coordinateLieInclusion ℂ M v)

omit [Fintype J] in
private theorem blockEnv_unitU (v : J) (i j : Fin n) :
    blockEnv v (VermaGL.unitU n i j) = E v i j := by
  rw [VermaGL.unitU, map_generator]
  rfl

omit [Fintype J] in
private theorem blockEnv_gel (v : J) (r : ℕ) :
    blockEnv v (VermaCentral.gel n r) = G v r := by
  have hm : (blockEnv v).mapMatrix (VermaCentral.Gm n) = Kostant.genMat ℂ (fun _ : J => n) v := by
    ext i j
    exact blockEnv_unitU v i j
  rw [VermaCentral.gel, Kostant.gel, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change ((blockEnv v).mapMatrix (VermaCentral.Gm n ^ r)) i i = _
  rw [map_pow, hm]
  rfl

private theorem derivation_prod_eq_zero (d : Derivation ℂ R R) {L : Type*}
    (s : Finset L) (f : L → R) (h : ∀ i ∈ s, d (f i) = 0) : d (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, d.leibniz, h i (mem_insert_self i s),
      ih (fun j hj => h j (mem_insert_of_mem hj))]
    simp

variable (a : J → Fin n → R) (D : J → Fin n → Derivation ℂ R R)
variable (hc : ∀ v i j, Commute (D v i).toLinearMap (D v j).toLinearMap)

local notation "δ" => (fun v => Matrix.det (Matrix.vandermonde (a v)))
local notation "P" => (fun v i => Derivation.toLinearMap (D v i))

/-- The product Vandermonde gives the same constant-coefficient radial action for
each block Gelfand element. The Cartan derivations in one block kill the other
blocks' coordinates. -/
def MatrixProductRadialFormulaStatement : Prop :=
  (∀ v i j, i ≠ j → IsUnit (a v i - a v j)) →
    (∀ v i w j, D v i (a w j) = if w = v ∧ j = i then a w j else 0) →
    ∀ T : U →ₗ[ℂ] R,
      (∀ v i j u, a v j * T (E v i j * u) = a v i * T (u * E v i j)) →
      (∀ v i u, T (E v i i * u) = D v i (T u)) →
      ∀ z : U, (∀ u, Commute z u) →
        ∀ v r, (∏ w, δ w) * T (G v r * z) =
          matrixRadialSpectralEvaluation (P v) (hc v) (matrixRadialPolynomialSymbol ℂ r)
            ((∏ w, δ w) * T z)

theorem matrixProductRadialFormula : MatrixProductRadialFormulaStatement a D hc := by
  intro ha hD T hT hdiag z hz v r
  let c := ∏ w ∈ univ.erase v, δ w
  have hconst (i : Fin n) : D v i c = 0 := by
    apply derivation_prod_eq_zero
    intro w hw
    rw [Matrix.det_vandermonde]
    apply derivation_prod_eq_zero
    intro p _
    apply derivation_prod_eq_zero
    intro q _
    simp [map_sub, hD, (mem_erase.mp hw).1]
  let Tv : VermaGL.glU n →ₗ[ℂ] R := (LinearMap.mulLeft ℂ c).comp
    (T.comp ((LinearMap.mulRight ℂ z).comp (blockEnv v).toLinearMap))
  have hTv (u : VermaGL.glU n) : Tv u = c * T (blockEnv v u * z) := rfl
  have hD' (i j : Fin n) : D v i (a v j) = if j = i then a v j else 0 := by
    simpa using hD v i v j
  have htwist (i j : Fin n) (u : VermaGL.glU n) :
      a v j * Tv (VermaGL.unitU n i j * u) =
        a v i * Tv (u * VermaGL.unitU n i j) := by
    simp only [hTv, map_mul, blockEnv_unitU, mul_assoc]
    rw [mul_left_comm (a v j) c, mul_left_comm (a v i) c, hT,
      mul_assoc (blockEnv v u) z, (hz (E v i j)).eq]
  have hd (i : Fin n) (u : VermaGL.glU n) : Tv (VermaGL.unitU n i i * u) = D v i (Tv u) := by
    rw [hTv, hTv, map_mul (blockEnv v), blockEnv_unitU, mul_assoc, hdiag,
      Derivation.leibniz, hconst]
    simp only [smul_eq_mul, mul_zero, add_zero]
  have h := matrixRadialTraceFormula (a v) (D v) (hc v) (ha v) hD' Tv htwist hd
    1 (fun _ _ => Commute.one_left _) r
  have hc' : c * δ v = ∏ w, δ w := prod_erase_mul univ δ (mem_univ v)
  simpa only [hTv, map_mul, map_one, mul_one, one_mul, blockEnv_gel, ← mul_assoc, mul_comm (δ v) c,
    hc'] using h

end Langlands.Archimedean
