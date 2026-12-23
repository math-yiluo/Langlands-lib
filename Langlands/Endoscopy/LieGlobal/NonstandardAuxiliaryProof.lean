import Langlands.Endoscopy.LieGlobal.NonstandardAuxiliary
import Langlands.Endoscopy.Weighted.UniformFiniteExceptionProof
import Langlands.Global.CompletionResidueAdic

/-! # From a rank bound to simultaneous nonstandard units -/

namespace Langlands.Endoscopy.LieGlobal

open Langlands.Global Langlands.Global.CompletionPadic Langlands.GaloisRepresentation
open Weighted Nonstandard

/-- The residue characteristic used for local transfer is the rational prime
under the place, for the valuation on the actual completion. -/
theorem completionResiduePrime {k : Type} [Field k] [NumberField k] (v : FinitePlace k) :
    letI := FiniteCompletion.valuativeRel v
    letI := FiniteCompletion.isNonarchimedeanLocalField v
    ringChar (LocalField.ResidueField (FiniteCompletion k v)) = residuePrime v := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let e := (FiniteCompletion.canonicalResidueEquiv v).trans
    (CompletionResidue.adicResidueEquiv k v).symm
  have : CharP (LocalField.ResidueField (FiniteCompletion k v)) (residueCharacteristic v) :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective _
  exact (ringChar.eq _ (residueCharacteristic v)).trans (residueCharacteristic_eq_residuePrime v)

private theorem rationalUnit_of_unexcluded {k : Type} [Field k] [NumberField k]
    (v : FinitePlace k) (C : ℕ) (s : Finset ℚ) (hs : 0 ∉ s)
    (hp : residuePrime v ∉ excludedPrimes k ∅ s C) (b : ℚ) (hb : b ∈ s) :
    RatPrimeUnit (residuePrime v) b := by
  have hne : b ≠ 0 := fun h => hs (h ▸ hb)
  have h : residuePrime v ∉ b.num.natAbs.primeFactors ∪ b.den.primeFactors :=
    fun h => hp (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨b, hb, h⟩)))
  rw [Finset.mem_union, not_or] at h
  have p := (residuePrime_fact v).out
  exact ⟨fun hd => h.1 (p.mem_primeFactors hd (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hne))),
    fun hd => h.2 (p.mem_primeFactors hd b.den_ne_zero)⟩

/-- A single set of places works for all the indicated triples and parameters. -/
theorem nonstandardAuxiliaryUnit : NonstandardAuxiliaryUnitStatement := by
  classical
  intro hunit k _ _ v₀ bad n L scales hzero
  obtain ⟨N, hN⟩ := hunit n
  let s := scales ∪ scales.image (·⁻¹)
  have hs : 0 ∉ s := by simp [s, hzero]
  obtain ⟨S, hsub, hS, hgood⟩ :=
    uniformFiniteException k (insert v₀ bad) ∅ s (max L N) hs
  refine ⟨S, hsub (Finset.mem_insert_self _ _), (Finset.subset_insert _ _).trans hsub, ?_⟩
  intro v hv
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let : CharZero (FiniteCompletion k v) := Algebra.charZero_of_charZero k _
  have hp : residuePrime v ∉ excludedPrimes k ∅ s (max L N) :=
    fun h => hv ((hS v).mpr (.inr h))
  obtain ⟨hbound, _, _, hsc⟩ := hgood v hv
  obtain ⟨hL, hlarge⟩ := max_lt_iff.mp hbound
  have heq : ringChar (LocalField.ResidueField (FiniteCompletion k v)) = residuePrime v :=
    completionResiduePrime v
  have hrat (b : ℚ) (hb : b ∈ s) :
      RatPrimeUnit (ringChar (LocalField.ResidueField (FiniteCompletion k v))) b := by
    rw [heq]
    exact rationalUnit_of_unexcluded v (max L N) s hs hp b hb
  refine ⟨heq.symm ▸ hL, fun b hb => ⟨hsc b hb, hrat b hb⟩, ?_⟩
  intro K _ _ _ _ A B T hA hB hT
  exact hN T hA hB (heq.symm ▸ hlarge) fun i => ⟨(T.roots i).1, hrat _ (hT i)⟩

end Langlands.Endoscopy.LieGlobal
