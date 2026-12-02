import Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement
import Langlands.Automorphic.CuspidalArchimedeanPairRegularityProof
import Langlands.Automorphic.CuspidalUnitaryContragredientExistenceProof
import Langlands.Automorphic.Unramified.CyclicPrimeSingletonBaseChange
import Langlands.Global.Factors.CuspidalArchimedeanParameterPartial
import Langlands.Global.RankinSelberg.ComplexPlaceContragredientReduction
import Langlands.Global.RankinSelberg.ComplexPlaceParameterIrreducibleProof
import Langlands.Global.RankinSelberg.ComplexStandardPairingParameterProof

/-! # Unlinkedness of unitary isobaric complex-place parameters

An ordered pair of characters with two negative integral exponent differences gives a pole
in the right half-plane for the pair factor of their constituents, with the second
constituent taken in its contragredient. Cuspidal pair regularity excludes this pole.
-/

set_option autoImplicit false

universe uF

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.RankinSelbergGlobal Langlands.LocalFactor.Archimedean

/-- Negative integral exponent differences give a pole at the negative of their maximum. -/
private theorem complexPairLFactor_isPole_of_negative_differences
    {xs ys : List ComplexCharacterData} {d e : ComplexCharacterData} {p q : ℤ}
    (hd : d ∈ xs) (he : e.inv ∈ ys) (hpneg : p < 0) (hqneg : q < 0)
    (hp : (d.exponent + (d.weight : ℂ) / 2) - (e.exponent + (e.weight : ℂ) / 2) = p)
    (hq : (d.exponent - (d.weight : ℂ) / 2) - (e.exponent - (e.weight : ℂ) / 2) = q) :
    ∃ s : ℂ, 1 ≤ s.re ∧ (complexPairLFactor xs ys).IsPole s := by
  let c := d.mul e.inv
  have hc : c ∈ complexPairBlocks xs ys :=
    List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨e.inv, he, rfl⟩⟩
  have hx : c.exponent + (c.weight : ℂ) / 2 = (p : ℂ) := by
    change (d.exponent + -e.exponent) + ((d.weight + -e.weight : ℤ) : ℂ) / 2 = _
    push_cast
    linear_combination hp
  have hy : c.exponent - (c.weight : ℂ) / 2 = (q : ℂ) := by
    change (d.exponent + -e.exponent) - ((d.weight + -e.weight : ℤ) : ℂ) / 2 = _
    push_cast
    linear_combination hq
  have hw : c.weight = p - q := by
    exact_mod_cast (show (c.weight : ℂ) = (p : ℂ) - (q : ℂ) by
      linear_combination hx - hy)
  have hshift : c.exponent + (c.weight.natAbs : ℂ) / 2 = (max p q : ℤ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases le_total q p with h | h
    · rw [max_eq_left h, abs_of_nonneg (by omega : 0 ≤ c.weight)]
      exact hx
    · rw [max_eq_right h, abs_of_nonpos (by omega : c.weight ≤ 0), Int.cast_neg,
        neg_div, ← sub_eq_add_neg]
      exact hy
  refine ⟨-((max p q : ℤ) : ℂ), ?_, ?_⟩
  · have hm : max p q < 0 := max_lt hpneg hqneg
    have hs : (1 : ℤ) ≤ -(max p q) := by omega
    rw [Complex.neg_re, Complex.intCast_re]
    exact_mod_cast hs
  · exact (complexLFactor_isPole (complexPairBlocks xs ys) _).mpr
      ⟨c, hc, 0, by simp only [hshift, neg_add_cancel, Nat.cast_zero, neg_zero]⟩

/-- The complex-place characters of all the cuspidal constituents of a unitary isobaric
datum form an unlinked list. -/
theorem isobaricComplexParameterUnlinked : IsobaricComplexParameterUnlinkedStatement.{uF} := by
  intro F _ _ _ D v ds hD hds
  obtain ⟨n, σ, hσ, params, hparams, hperm⟩ := hds
  have hunit (j : Fin n) : (σ j).2.toOperatorClass.IsUnitarizable :=
    hD _ (hσ ▸ Multiset.mem_map_of_mem σ (Finset.mem_univ_val j))
  choose T hT using fun j : Fin n => (σ j).2.exists_representative
  have hTparam (j : Fin n) : (T j).realization.HasComplexPlaceParameter v (params j) := by
    have h := hparams j
    change (σ j).2.HasComplexPlaceParameter v (params j) at h
    rw [← hT j] at h
    exact h
  have hcentral (j : Fin n) := (T j).hasUnitaryCentralCharacter_of_isUnitarizable (by
    have h := hunit j
    rw [← hT j] at h
    exact h)
  choose Td hTd using fun j : Fin n =>
    cuspidalUnitaryContragredientExistence F (σ j).1 (T j) (hcentral j)
  choose dualParams hdualParams using fun j : Fin n =>
    exists_cuspidalComplexPlaceParameter (Td j) v
  have hinv (j : Fin n) : (dualParams j).Perm ((params j).map ComplexCharacterData.inv) :=
    complexPlaceContragredientParameterReduction complexPlaceParameterIrreducible
      complexStandardPairingParameter F (σ j).1 (T j) (Td j) (hTd j).1
      v (params j) (dualParams j) (hTparam j) (hdualParams j)
  have hreg (i j : Fin n) :=
    (cuspidalArchimedeanPairRegularity F (σ i).1 (σ j).1 (T i) (Td j)
      (hcentral i) (hTd j).2).2 v (params i) (dualParams j) (hTparam i) (hdualParams j)
  have hinv_mem (j : Fin n) {e : ComplexCharacterData} (he : e ∈ params j) :
      e.inv ∈ dualParams j :=
    (hinv j).mem_iff.mpr (List.mem_map_of_mem he)
  unfold Langlands.Archimedean.IsComplexUnlinked
  refine List.pairwise_of_forall_mem_list fun d hd e he => ?_
  obtain ⟨_, hl, hd⟩ := List.mem_flatten.mp (hperm.mem_iff.mp hd)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨_, hl, he⟩ := List.mem_flatten.mp (hperm.mem_iff.mp he)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
  rintro ⟨p, q, hpq, hp, hq⟩
  rcases mul_pos_iff.mp hpq with ⟨hp0, hq0⟩ | ⟨hp0, hq0⟩
  · obtain ⟨s, hs, hpole⟩ :=
      complexPairLFactor_isPole_of_negative_differences he (hinv_mem i hd)
        (neg_neg_of_pos hp0) (neg_neg_of_pos hq0)
        (by simpa only [Int.cast_neg, neg_sub] using congrArg Neg.neg hp)
        (by simpa only [Int.cast_neg, neg_sub] using congrArg Neg.neg hq)
    exact hreg j i s hs hpole
  · obtain ⟨s, hs, hpole⟩ :=
      complexPairLFactor_isPole_of_negative_differences hd (hinv_mem j he) hp0 hq0 hp hq
    exact hreg i j s hs hpole

end Langlands.Automorphic
