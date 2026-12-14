import Langlands.Shimura.Unitary.HarrisClozelOrthogonalGenerators
import Langlands.Shimura.Unitary.HarrisClozelPrimeCoordinates

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000

open NumberField Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.Unramified.WeakInduction

namespace Langlands.Shimura.HarrisClozel
open KottwitzUnramified

variable (F : Type) [Field F] [NumberField F] (q : Global.FinitePlace ℚ) (n : ℕ)
local notation "W" => FinitePlacesAbove F q
local notation "M" => Matrix (Fin n) (Fin n) ℚ
local notation "K[" w "]" => (w : W).1.adicCompletion F
local notation "O[" w "]" => (w : W).1.adicCompletionIntegers F
local notation "L[" w "]" => Matrix (Fin n) (Fin n) K[w]

/-- Extend a rational matrix to all the completions at a rational prime. -/
def rationalMatrixFamily : M →+* MatrixProduct F q n :=
  RingHom.pi fun w : W => (algebraMap ℚ K[w]).mapMatrix

theorem rationalMatrixFamily_apply (x : M) (w : W) (i j : Fin n) :
    rationalMatrixFamily F q n x w i j = algebraMap ℚ K[w] (x i j) := rfl

private theorem eventually_rat_integral (a : ℚ) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ w : FinitePlacesAbove F q,
      algebraMap ℚ (w.1.adicCompletion F) a ∈ w.1.adicCompletionIntegers F := by
  apply eventually_forall_finitePlacesAbove (P := fun w : Global.FinitePlace F =>
    algebraMap ℚ (w.adicCompletion F) a ∈ w.adicCompletionIntegers F)
  have h : ∀ᶠ w : Global.FinitePlace F in cofinite,
      algebraMap F (w.adicCompletion F) (a : F) ∈ w.adicCompletionIntegers F :=
    (algebraMap F (FiniteAdeles F) (a : F)).2
  filter_upwards [h] with w hw
  simpa only [map_ratCast, eq_ratCast] using hw

theorem eventually_rationalMatrixFamily_integral (x : M) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite,
      rationalMatrixFamily F q n x ∈ integralMatrices F q n := by
  have h := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_rat_integral F (x i j)
  filter_upwards [h] with q hq w i j
  exact hq i j w

/-- The selected component of a change of coordinates preserves integrality on
rational isometries integral with their inverses throughout the fibre. -/
def PreservesIntegralIsometries (w : W) (e : L[w] ≃ₐ[K[w]] L[w]) : Prop :=
  ∀ g : Mˣ, IsAntiDiagonalIsometry g →
    rationalMatrixFamily F q n g.val ∈ integralMatrices F q n →
    rationalMatrixFamily F q n g.inv ∈ integralMatrices F q n →
    e (rationalMatrixFamily F q n g.val w) ∈ (O[w]).toSubring.matrix

private def eventualIntegralSubalgebra : Subalgebra ℚ M where
  carrier := {x | ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ w : FinitePlacesAbove F q,
    ∀ e : Matrix (Fin n) (Fin n) (w.1.adicCompletion F) ≃ₐ[w.1.adicCompletion F]
      Matrix (Fin n) (Fin n) (w.1.adicCompletion F), PreservesIntegralIsometries F q n w e →
      e (rationalMatrixFamily F q n x w) ∈ (w.1.adicCompletionIntegers F).toSubring.matrix}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred] at hx hy ⊢
    filter_upwards [hx, hy] with q h₁ h₂ w e he
    rw [map_mul, Pi.mul_apply, map_mul]
    exact mul_mem (h₁ w e he) (h₂ w e he)
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred] at hx hy ⊢
    filter_upwards [hx, hy] with q h₁ h₂ w e he
    rw [map_add, Pi.add_apply, map_add]
    exact add_mem (h₁ w e he) (h₂ w e he)
  algebraMap_mem' a := by
    filter_upwards [eventually_rat_integral F a] with q hq w e _
    have he : rationalMatrixFamily F q n (algebraMap ℚ M a) w =
        algebraMap (w.1.adicCompletion F) _ (algebraMap ℚ (w.1.adicCompletion F) a) := by
      ext i j
      rw [rationalMatrixFamily_apply, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
      split <;> simp
    rw [he, AlgEquiv.commutes]
    intro i j
    rw [Matrix.algebraMap_matrix_apply]
    split
    · exact hq w
    · exact zero_mem _

private theorem integral_of_single (w : W) (e : L[w] ≃ₐ[K[w]] L[w])
    (he : ∀ i j, e (Matrix.single i j 1) ∈ (O[w]).toSubring.matrix)
    (x : L[w]) (hx : x ∈ (O[w]).toSubring.matrix) : e x ∈ (O[w]).toSubring.matrix := by
  rw [Matrix.matrix_eq_sum_single x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_sum]
  refine sum_mem fun j _ => ?_
  have hj : Matrix.single i j (x i j) = x i j • Matrix.single i j (1 : K[w]) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hj, map_smul]
  intro k l
  exact (O[w]).toSubring.mul_mem (hx i j) (he i j k l)

/-- At almost all rational primes the isometry condition suffices, uniformly
in the component and the automorphism, for preservation of all integral matrices. -/
theorem eventually_integral_of_isometries :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ w : FinitePlacesAbove F q,
    ∀ e : Matrix (Fin n) (Fin n) (w.1.adicCompletion F) ≃ₐ[w.1.adicCompletion F]
      Matrix (Fin n) (Fin n) (w.1.adicCompletion F), PreservesIntegralIsometries F q n w e →
    ∀ x ∈ (w.1.adicCompletionIntegers F).toSubring.matrix, e x ∈
      (w.1.adicCompletionIntegers F).toSubring.matrix := by
  have hs : ∀ g : Mˣ, IsAntiDiagonalIsometry g → g.val ∈ eventualIntegralSubalgebra F n := by
    intro g hg
    filter_upwards [eventually_rationalMatrixFamily_integral F n g.val,
      eventually_rationalMatrixFamily_integral F n g.inv] with q h₁ h₂ w e he
    exact he g hg h₁ h₂
  have hm := single_mem_of_antiDiagonalIsometries _ hs
  simp only [eventualIntegralSubalgebra] at hm
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hm i))] with q hq w e he
  apply integral_of_single F q n w e
  intro i j
  have hij := hq i j w e he
  have eq : rationalMatrixFamily F q n (Matrix.single i j 1) w = Matrix.single i j 1 := by
    ext k l
    rw [rationalMatrixFamily_apply, Matrix.single_apply, Matrix.single_apply]
    split <;> simp
  rwa [eq] at hij

end Langlands.Shimura.HarrisClozel
