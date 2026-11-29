import Langlands.Algebra.NumberFieldBrauerProfileRealization
import Langlands.Shimura.Unitary.DivisionFromBrauerOrder

/-! # A central division algebra with a prescribed two-place Brauer profile -/

noncomputable section

universe u

namespace Langlands.JacquetLanglands

open NumberField hiding FinitePlace
open Global Langlands.Brauer CentralSimple ClassFieldTheory.Local
open Shimura.FiniteUnitary (IsDivisionAt IsSplitAt)
open scoped TensorProduct

/-- The invariant of the actual scalar extension of a central simple algebra to
the indicated finite completion. -/
def completionBrauerInvariant {K : Type u} [Field K] [NumberField K]
    (A : CSA.{u, u} K) (v : FinitePlace K) : RationalModIntegers :=
  letI := FiniteCompletion.valuativeRel v
  letI := FiniteCompletion.isNonarchimedeanLocalField v
  localBrauerInvariant (FiniteCompletion K v)
    (classOf (baseChange (FiniteCompletion K v) A))

variable {K : Type u} [Field K] [NumberField K]

private theorem completionClass_order (A : CSA.{u, u} K) (v : FinitePlace K) :
    addOrderOf (classOf (baseChange (FiniteCompletion K v) A)) =
      addOrderOf (completionBrauerInvariant A v) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (addOrderOf_injective
    (localBrauerInvariant (FiniteCompletion K v)).toAddMonoidHom
    (localBrauerInvariant (FiniteCompletion K v)).injective _).symm

/-- Opposite invariants of order `n` at two different finite places of a
totally complex number field are realized by a degree-`n` division algebra.
Both specified completions are division algebras and the other finite
completions are split. -/
theorem exists_twoPlaceDivisionAlgebra [IsTotallyComplex K]
    (v w : FinitePlace K) (hvw : v ≠ w)
    {n : ℕ} (hn : 0 < n) (a : RationalModIntegers) (ha : addOrderOf a = n) :
    ∃ A : CSA.{u, u} K, Module.finrank K A = n ^ 2 ∧
      (∀ x : A, x ≠ 0 → IsUnit x) ∧
      completionBrauerInvariant A v = a ∧ completionBrauerInvariant A w = -a ∧
      IsDivisionAt K A v ∧ IsDivisionAt K A w ∧
      ∀ p : FinitePlace K, p ≠ v → p ≠ w → IsSplitAt K A p n := by
  classical
  let S : Finset (FinitePlace K) := {v, w}
  let b (p : FinitePlace K) := if p = v then a else if p = w then -a else 0
  have hzero (p : FinitePlace K) (hp : p ∉ S) : b p = 0 := by
    have h : p ≠ v ∧ p ≠ w := by simpa [S] using hp
    simp [b, h.1, h.2]
  have hann : n • a = 0 := ha ▸ addOrderOf_nsmul_eq_zero a
  have hkill (p : FinitePlace K) (hp : p ∈ S) : n • b p = 0 := by
    have h : p = v ∨ p = w := by simpa [S] using hp
    rcases h with rfl | rfl
    · simpa [b] using hann
    · simp [b, hvw.symm, hann]
  have hsum : ∑ p ∈ S, b p = 0 := by
    have hv : v ∉ ({w} : Finset (FinitePlace K)) := by simpa using hvw
    simp [S, Finset.sum_insert hv, b, hvw.symm]
  obtain ⟨A, hdim, hprofile⟩ :=
    numberFieldBrauerProfileRealization K S b hzero n hn hkill hsum
  have hprofile' (p : FinitePlace K) : completionBrauerInvariant A p = b p := hprofile p
  have hv : completionBrauerInvariant A v = a := by simpa [b] using hprofile' v
  have hw : completionBrauerInvariant A w = -a := by simpa [b, hvw.symm] using hprofile' w
  have hdeg : reducedDegree K A = n := by rw [reducedDegree, hdim, Nat.sqrt_eq]
  have hdegAt (p : FinitePlace K) :
      reducedDegree (FiniteCompletion K p) (baseChange (FiniteCompletion K p) A) = n := by
    change Nat.sqrt (Module.finrank (FiniteCompletion K p) (FiniteCompletion K p ⊗[K] A)) = n
    rw [Module.finrank_baseChange, hdim, Nat.sqrt_eq]
  have hvOrder : addOrderOf (classOf (baseChange (FiniteCompletion K v) A)) = n := by
    rw [completionClass_order, hv, ha]
  have hwOrder : addOrderOf (classOf (baseChange (FiniteCompletion K w) A)) = n := by
    rw [completionClass_order, hw, addOrderOf_neg, ha]
  have hglob : addOrderOf (classOf A) = reducedDegree K A := by
    apply Nat.dvd_antisymm (addOrderOf_classOf_dvd_reducedDegree A)
    rw [hdeg, ← hvOrder, ← scalarExtension_classOf]
    exact addOrderOf_map_dvd (scalarExtension (FiniteCompletion K v)) (classOf A)
  refine ⟨A, hdim.trans (pow_two n).symm, isUnit_of_order_eq_reducedDegree A hglob,
    hv, hw, ?_, ?_, ?_⟩
  · exact isUnit_of_order_eq_reducedDegree _ (hvOrder.trans (hdegAt v).symm)
  · exact isUnit_of_order_eq_reducedDegree _ (hwOrder.trans (hdegAt w).symm)
  · intro p hpv hpw
    let P := FiniteCompletion K p
    let C := baseChange P A
    let := FiniteCompletion.valuativeRel p
    let := FiniteCompletion.isNonarchimedeanLocalField p
    have hInv : localBrauerInvariant P (classOf C) = 0 := by
      change completionBrauerInvariant A p = 0
      simpa [b, hpv, hpw] using hprofile' p
    have hclass : classOf C = 0 :=
      (localBrauerInvariant P).injective (hInv.trans (map_zero _).symm)
    obtain ⟨m, _, ⟨e⟩⟩ := (classOf_eq_zero_iff C).mp hclass
    have hm : n = m := Nat.mul_self_inj.mp (by
      rw [← hdim, ← finrank_eq_mul_self_of_algEquiv_matrix e]
      exact Module.finrank_baseChange.symm)
    exact ⟨hm ▸ e⟩

end Langlands.JacquetLanglands
