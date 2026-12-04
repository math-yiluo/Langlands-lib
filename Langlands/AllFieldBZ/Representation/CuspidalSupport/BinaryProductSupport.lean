import Langlands.AllFieldBZ.Representation.CuspidalSupport.ProductConstituentSupportProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductOrderedAssembly
import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductMirabolicSupportShiftProof

/-! Additivity of actual cuspidal support in all binary ranks. -/

noncomputable section

open CategoryTheory

namespace Langlands.AllFieldBZ.CuspidalSupport

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Derivative (generalLinearRankCast)
open Langlands.AllFieldBZ.Classification.SegmentProductOrderedAssembly
open Langlands.AllFieldBZ.Classification.CuspidalProductMirabolicSupportShiftProof
  (eq_zero_of_isSupercuspidalSupport)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- An irreducible subquotient inherits the supplied support of its source. -/
theorem support_of_subquotient {n : ℕ}
    {A D : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {s : Multiset (CuspidalDatum.{uV,uF} T)}
    (hA : T.IsSupercuspidalSupport A s)
    (hD : letI := T.topology; D.IsIrreducible)
    (hDA : letI := T.topology; SmoothRep.IsSubquotient D A) : T.IsSupercuspidalSupport D s := by
  let _ := T.topology
  obtain ⟨r, ρ, hρ, h, reps, hReps, _, hA⟩ := hA
  exact ⟨r, ρ, hρ, h, reps, hReps, hD, smoothSubquotientTransitivity ℂ _ _ _ _ hDA hA⟩

private theorem support_rankCast {a b : ℕ} (e : a = b)
    {A : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {s : Multiset (CuspidalDatum.{uV,uF} T)} (hA : T.IsSupercuspidalSupport A s) :
    T.IsSupercuspidalSupport ((generalLinearRankCast T e).obj A) s := by
  cases e
  exact hA

/-- A constituent of the binary product has the sum of the supplied supports.
At a zero rank the irreducible tensor factor is a scalar line. -/
theorem binaryProductConstituentSupport {a b : ℕ} :
    letI := T.topology
    ∀ {X : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier)}
      {Y : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier)}
      {D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (a + b) F.Carrier)}
      {s t : Multiset (CuspidalDatum.{uV,uF} T)},
      T.IsSupercuspidalSupport X s → T.IsSupercuspidalSupport Y t → D.IsIrreducible →
      SmoothRep.IsSubquotient D ((T.binaryNormalizedProductFunctor a b).obj (X, Y)) →
      T.IsSupercuspidalSupport D (s + t) := by
  let _ := T.topology
  intro X Y D s t hX hY hD hOcc
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hXirr : X.IsIrreducible := by obtain ⟨_, _, _, _, _, _, h, _⟩ := hX; exact h
    obtain ⟨e⟩ := nonempty_iso_omit_left_line T X Y
      (Classification.SegmentProductRankZero.finrank_one_of_irreducible X hXirr)
    rw [eq_zero_of_isSupercuspidalSupport rfl hX, zero_add t]
    exact support_of_subquotient T (support_rankCast T (Nat.zero_add b).symm hY)
      hD (hOcc.of_iso_right e)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hYirr : Y.IsIrreducible := by obtain ⟨_, _, _, _, _, _, h, _⟩ := hY; exact h
    obtain ⟨e⟩ := nonempty_iso_omit_right_line T X Y
      (Classification.SegmentProductRankZero.finrank_one_of_irreducible Y hYirr)
    rw [eq_zero_of_isSupercuspidalSupport rfl hY, add_zero s]
    exact support_of_subquotient T hX hD (hOcc.of_iso_right e)
  let B := BlockShape.binary a b ha hb
  let A := (T.binaryPairFamilyFunctor ha hb).obj (X, Y)
  let S : Fin B.length → Multiset (CuspidalDatum.{uV,uF} T) := Fin.cases s (fun _ => t)
  have hSupport : ∀ i, T.IsSupercuspidalSupport (A i) (S i) := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
  have h := productConstituentSupport.{uF,uV} T (a + b) B A S hSupport D hD
    (hOcc.of_iso_right ((T.binaryNormalizedProductPositiveIso ha hb).app (X, Y)))
  change T.IsSupercuspidalSupport D (∑ i : Fin 2, S i) at h
  rw [Fin.sum_univ_two] at h
  exact h

end Langlands.AllFieldBZ.CuspidalSupport
