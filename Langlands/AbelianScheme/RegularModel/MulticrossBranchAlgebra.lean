import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundStatement
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.RingTheory.Finiteness.Basic

/-! # The finite branch algebra of the multicross ring -/

universe u

open scoped BigOperators

noncomputable section

namespace Langlands.AbelianScheme

variable (k : Type u) [Field k] (r : ℕ)

/-- The diagonal map from a power-series ring to the multicross ring. -/
def multicrossDiagonal : PowerSeries k →ₐ[k] multicrossRing k r where
  toFun f := ⟨fun _ ↦ f, fun _ _ ↦ rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The product of the branch rings is finite over the multicross subalgebra. -/
theorem finite_multicrossBranchAlgebra : Module.Finite (multicrossRing k r) (Fin r → PowerSeries k) := by
  classical
  let E (i : Fin r) : Fin r → PowerSeries k := Pi.single i 1
  refine ⟨⟨Finset.univ.image E, top_unique ?_⟩⟩
  intro x _
  have hx : x = ∑ i : Fin r, multicrossDiagonal k r (x i) • E i := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · change x i = x i * E i i
      simp [E]
    · intro j _ hji
      change x j * E j i = 0
      simp [E, hji, Ne.symm hji]
    · simp
  rw [hx]
  exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))

/-- The series with uniformizer on every branch, regarded as an element of the multicross
ring. Its image in the branch algebra belongs to the conductor. -/
def multicrossParameter : multicrossRing k r := multicrossDiagonal k r PowerSeries.X

/-- The common uniformizer times any tuple of branch series has zero residues. -/
theorem multicrossParameter_mul_mem (f : Fin r → PowerSeries k) :
    (multicrossParameter k r).val * f ∈ multicrossRing k r := by
  intro i j
  change PowerSeries.constantCoeff (PowerSeries.X * f i) =
    PowerSeries.constantCoeff (PowerSeries.X * f j)
  simp

/-- The common uniformizer is a non-zero-divisor in the branch algebra. -/
theorem multicrossParameter_mem_nonZeroDivisors :
    (multicrossParameter k r).val ∈ nonZeroDivisors (Fin r → PowerSeries k) := by
  have h (f : Fin r → PowerSeries k) (hf : f * (multicrossParameter k r).val = 0) : f = 0 := by
    funext i
    have h' : f i * PowerSeries.X = 0 := congrFun hf i
    exact (mul_eq_zero.mp h').resolve_right PowerSeries.X_ne_zero
  exact ⟨fun f hf ↦ h f (by simpa [mul_comm] using hf), h⟩

end Langlands.AbelianScheme
