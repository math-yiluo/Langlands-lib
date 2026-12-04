import Langlands.Representation.Aubert.LocalFieldBinaryProductExactLengthProof
import Langlands.Representation.Smooth.ConstituentSupport
import Langlands.Representation.Filtration.ExactConstituentExtraction

/-! Actual factor constituents in a normalized binary product. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.SmoothRep Langlands.SmoothRep.FiniteLengthGrothendieckGroup
open Langlands.SmoothRep.IrreducibleGrothendieckProof Langlands.ObjectRepFiltration
open Langlands.VirtualRepresentation

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- Separate exactness and finite length for the given local-field package. -/
theorem binaryProductExactLength (a b : ℕ) :
    letI := T.topology
    let Φ := T.binaryNormalizedProductFunctor.{uF,max uF uV} a b
    PreservesFiniteLength₂ Φ ∧ PreservesFiniteLengthShortExactLeft Φ ∧
      PreservesFiniteLengthShortExactRight Φ := by
  cases F with
  | mk K => exact Aubert.localFieldBinaryProductExactLength.{uF,uV} K T a b

/-- Every irreducible constituent of the product occurs in the product of
actual irreducible constituents of its two finite-length factors. -/
theorem exists_irreducible_factor_subquotients_of_binaryProduct {a b : ℕ} :
    letI := T.topology
    ∀ (A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier))
      (B : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier)),
    A.HasFiniteLength → B.HasFiniteLength →
    ∀ D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (a + b) F.Carrier),
      D.IsIrreducible →
      SmoothRep.IsSubquotient D ((T.binaryNormalizedProductFunctor a b).obj (A, B)) →
      ∃ (E : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier))
        (H : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier)),
        E.IsIrreducible ∧ SmoothRep.IsSubquotient E A ∧
        H.IsIrreducible ∧ SmoothRep.IsSubquotient H B ∧
        SmoothRep.IsSubquotient D ((T.binaryNormalizedProductFunctor a b).obj (E, H)) := by
  let _ := T.topology
  intro A B hA hB D hD hOcc
  let Φ := T.binaryNormalizedProductFunctor a b
  obtain ⟨hLength, hLeft, hRight⟩ := binaryProductExactLength.{uF,uV} T a b
  let mul := map₂ Φ hLength hLeft hRight
  obtain ⟨r, s, hs⟩ := MultiplicityAdditivityProof.exists_series hA
  obtain ⟨t, q, hq⟩ := MultiplicityAdditivityProof.exists_series hB
  let E (i : Fin r) := gradedSmooth s i
  let H (j : Fin t) := gradedSmooth q j
  let M (i : Fin r) (j : Fin t) : FiniteLengthObject ℂ (GeneralLinear (a + b) F.Carrier) :=
    ⟨Φ.obj (E i, H j), hLength _ _ (hasFiniteLength_of_isIrreducible (hs i))
      (hasFiniteLength_of_isIrreducible (hq j))⟩
  let I : FiniteLengthObject ℂ (GeneralLinear (a + b) F.Carrier) :=
    ⟨Φ.obj (A, B), hLength A B hA hB⟩
  have hClass : ofRepresentation I.val I.property =
      ∑ i : Fin r, ∑ j : Fin t, ofRepresentation (M i j).val (M i j).property := by
    rw [show ofRepresentation I.val I.property = mul (ofRepresentation A hA)
        (ofRepresentation B hB) from (map₂_objects Φ hLength hLeft hRight ⟨A,hA⟩ ⟨B,hB⟩).symm,
      ← realize_seriesClass s hs hA, ← realize_seriesClass q hq hB]
    simp only [seriesClass, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [realizeIrreducibles_generator_irreducibleIsoClass (E i) (hs i)
        (hasFiniteLength_of_isIrreducible (hs i)),
      realizeIrreducibles_generator_irreducibleIsoClass (H j) (hq j)
        (hasFiniteLength_of_isIrreducible (hq j))]
    exact map₂_objects Φ hLength hLeft hRight ⟨E i, hasFiniteLength_of_isIrreducible (hs i)⟩
      ⟨H j, hasFiniteLength_of_isIrreducible (hq j)⟩
  have hSome : ∃ i j, SmoothRep.IsSubquotient D (M i j).val := by
    by_contra hNone
    push Not at hNone
    have hPos := (compositionMultiplicity_pos_iff_isSubquotient I D hD).mpr hOcc
    have hZero (i : Fin r) (j : Fin t) : compositionMultiplicity (M i j) D = 0 :=
      Nat.eq_zero_of_not_pos (fun h =>
        hNone i j ((compositionMultiplicity_pos_iff_isSubquotient (M i j) D hD).mp h))
    have he := congrArg (fun x => factorMap x (irreducibleIsoClass D hD)) hClass
    simp only [map_sum, factorMap_ofRepresentation, Finsupp.finsetSum_apply,
      compositionFactors_apply, hZero, Nat.cast_zero, Finset.sum_const_zero] at he
    exact (Nat.ne_of_gt hPos) (Int.natCast_eq_zero.mp he)
  obtain ⟨i, j, hij⟩ := hSome
  exact ⟨E i, H j, hs i, s.smoothGradedObject_isSubquotient i,
    hq j, q.smoothGradedObject_isSubquotient j, hij⟩

end Langlands.AllFieldBZ.Classification
