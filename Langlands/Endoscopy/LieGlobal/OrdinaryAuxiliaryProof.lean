import Langlands.Endoscopy.LieGlobal.OrdinaryAuxiliary
import Langlands.Endoscopy.LieGlobal.NonstandardAuxiliaryProof

/-! # Simultaneous ordinary units over the auxiliary completions -/

namespace Langlands.Endoscopy.LieGlobal

open Global Global.CompletionPadic Weighted

/-- First exclude a finite set of places, then apply the rank-uniform local
identity to every eligible choice of the remaining data. -/
theorem ordinaryAuxiliaryUnit : OrdinaryAuxiliaryUnitStatement := by
  classical
  intro hunit k _ _ v₀ bad n L
  obtain ⟨N, hN⟩ := hunit n
  obtain ⟨S, hsub, _, hgood⟩ :=
    uniformFiniteException k (insert v₀ bad) ∅ ∅ (max L N) (by simp)
  refine ⟨S, hsub (Finset.mem_insert_self _ _), (Finset.subset_insert _ _).trans hsub, ?_⟩
  intro v hv
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let : CharZero (FiniteCompletion k v) := Algebra.charZero_of_charZero k _
  have hb : max L N < ringChar (LocalField.ResidueField (FiniteCompletion k v)) := by
    rw [completionResiduePrime v]
    exact (hgood v hv).1
  obtain ⟨hL, hlarge⟩ := max_lt_iff.mp hb
  refine ⟨hL, ?_⟩
  intro K _ _ _ G H _ _ _ _ C D hp hg ht hu hr
  exact hN C D hp hg ht hu hr hlarge

end Langlands.Endoscopy.LieGlobal
