import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Cyclic vectors from split matrix units -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module

variable {k X S Z : Type*} [Field k] [AddCommGroup X] [Module k X] [Module.Finite k X]
    [Fintype S] [DecidableEq S] {n : ℕ} [NeZero n]

/-- A representation with regular multiplicities is cyclic even for a family whose
linear span contains the matrix units. -/
theorem matrixUnitGenerator (a : Z → Module.End k X)
    (e : S → Fin n → Fin n → Module.End k X)
    (hcomp : ∀ s i j t l m x, e s i j (e t l m x) =
      if s = t ∧ j = l then e s i m x else 0)
    (hsum : ∀ x, ∑ s, ∑ i, e s i i x = x)
    (hrank : ∀ s, finrank k (LinearMap.range (e s 0 0)) = n)
    (hspan : ∀ s i j, e s i j ∈ Submodule.span k (Set.range a)) :
    ∃ v : X, Submodule.span k (Set.range fun z => a z v) = ⊤ := by
  classical
  let b := fun s => finBasisOfFinrankEq k _ (hrank s)
  let v : X := ∑ t, ∑ l, e t l 0 (b t l)
  let N := Submodule.span k (Set.range fun z => a z v)
  refine ⟨v, top_unique fun x _ => ?_⟩
  have hv (s : S) (i j : Fin n) : e s i j v = e s i 0 (b s j) := by
    simp only [v, map_sum, hcomp]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  have hmem (s : S) (i j : Fin n) : e s i 0 (b s j) ∈ N := by
    rw [← hv]
    have h : Submodule.span k (Set.range a) ≤ N.comap (LinearMap.applyₗ v) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨z, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self z)
    exact h (hspan s i j)
  change x ∈ N
  rw [← hsum x]
  refine N.sum_mem fun s _ => N.sum_mem fun i _ => ?_
  let y : LinearMap.range (e s 0 0) := ⟨e s 0 i x, e s 0 i x, by simp [hcomp]⟩
  have hy : e s i 0 y.val = e s i i x := by simp [y, hcomp]
  rw [← hy, ← (b s).sum_repr y]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
  exact N.sum_mem fun j _ => N.smul_mem _ (hmem s i j)

/-- The matrix unit at a single factor of the geometric algebra. -/
def splitUnit (k : Type*) [Field k] (s : S) (i j : Fin n) :
    S → Matrix (Fin n) (Fin n) k := Pi.single s (Matrix.single i j 1)

/-- A spanning family in a split algebra generates a cyclic orbit in every
representation with the multiplicities of the regular module. -/
theorem splitGenerator (ρ : (S → Matrix (Fin n) (Fin n) k) →ₐ[k] Module.End k X)
    (a : Z → S → Matrix (Fin n) (Fin n) k)
    (ha : Submodule.span k (Set.range a) = ⊤)
    (hrank : ∀ s, finrank k (LinearMap.range (ρ (splitUnit k s 0 0))) = n) :
    ∃ v : X, Submodule.span k (Set.range fun z => ρ (a z) v) = ⊤ := by
  refine matrixUnitGenerator (ρ ∘ a) (fun s i j => ρ (splitUnit k s i j)) ?_ ?_ hrank ?_
  · intro s i j t l m x
    have h : splitUnit k s i j * splitUnit k t l m =
        if s = t ∧ j = l then splitUnit k s i m else 0 := by
      funext u
      by_cases hs : s = t
      · subst t
        by_cases hj : j = l
        · subst l
          by_cases h : u = s <;> simp [splitUnit, h]
        · by_cases h : u = s <;>
            simp [splitUnit, h, hj, Matrix.single_mul_single_of_ne _ _ _ _ hj]
      · by_cases h : u = s
        · subst u; simp [splitUnit, hs]
        · simp [splitUnit, Pi.single_apply, hs, h]
    rw [← Module.End.mul_apply, ← map_mul, h]
    split <;> simp
  · intro x
    have h : (∑ s : S, ∑ i : Fin n, splitUnit k s i i) = 1 := by
      funext t
      simp only [Finset.sum_apply, splitUnit, Pi.single_apply]
      rw [Finset.sum_eq_single t]
      · simp [Matrix.sum_single_one]
      · intro s _ hs; simp [Ne.symm hs]
      · simp
    simpa only [map_sum, LinearMap.sum_apply, map_one, Module.End.one_apply] using
      congrArg (fun z => ρ z x) h
  · intro s i j
    have h : splitUnit k s i j ∈ Submodule.span k (Set.range a) := by rw [ha]; trivial
    have hm := Submodule.mem_map_of_mem (f := ρ.toLinearMap) h
    rw [Submodule.map_span, ← Set.range_comp] at hm
    exact hm

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
