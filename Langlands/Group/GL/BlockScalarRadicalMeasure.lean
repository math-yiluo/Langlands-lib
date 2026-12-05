import Langlands.Group.GL.BlockRadicalEntryMeasure
import Langlands.Group.GL.BlockRadicalShear
import Langlands.Group.GL.BlockUnipotentProductMeasure
import Langlands.Representation.CuspidalSupport.BlockPermutation

/-! # Scalar measures on block radical coordinates -/

noncomputable section

namespace Langlands.GeneralLinear.BlockShape

open MeasureTheory Set
open scoped BigOperators ENNReal

universe u

variable {n : ℕ} (B : BlockShape n)

/-- The number of scalar coordinates of the upper block radical. -/
def radicalEntryDimension : ℕ :=
  ∑ ij : B.UpperPair, B.size ij.val.1 * B.size ij.val.2

private theorem twice_radicalEntryDimension_add_diagonal :
    B.radicalEntryDimension + B.radicalEntryDimension +
      (∑ i, B.size i * B.size i) = n * n := by
  let I := Fin B.length × Fin B.length
  let w (ij : I) := B.size ij.1 * B.size ij.2
  let upper (ij : I) : ℕ := if ij.1 < ij.2 then w ij else 0
  let lower (ij : I) : ℕ := if ij.2 < ij.1 then w ij else 0
  let diagonal (ij : I) : ℕ := if ij.1 = ij.2 then w ij else 0
  have hu : ∑ ij, upper ij = B.radicalEntryDimension := by
    change (∑ ij : I, if ij.1 < ij.2 then w ij else 0) = _
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    simp [radicalEntryDimension, w, I, Finset.subtype_univ]
  have hl : ∑ ij, lower ij = ∑ ij, upper ij := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin B.length) (Fin B.length)) upper]
    apply Finset.sum_congr rfl
    intro ij _
    change (if ij.2 < ij.1 then B.size ij.1 * B.size ij.2 else 0) =
      if ij.2 < ij.1 then B.size ij.2 * B.size ij.1 else 0
    rw [mul_comm (B.size ij.1)]
  have hd : ∑ ij, diagonal ij = ∑ i, B.size i * B.size i := by
    rw [Fintype.sum_prod_type]
    simp [diagonal, w]
  have hsum : ∑ ij, w ij = n * n := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, B.size i * B.size j) = _
    simp_rw [← Finset.mul_sum, B.sum_eq]
    rw [← Finset.sum_mul, B.sum_eq]
  calc
    _ = (∑ ij, upper ij) + (∑ ij, lower ij) + ∑ ij, diagonal ij := by rw [hl, hu, hd]
    _ = ∑ ij, w ij := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ij _
      rcases lt_trichotomy ij.1 ij.2 with h | h | h
      · simp [upper, lower, diagonal, h, h.ne, h.not_gt]
      · simp [upper, lower, diagonal, h]
      · simp [upper, lower, diagonal, h, h.ne', h.not_gt]
    _ = _ := hsum

/-- Reordering the blocks preserves the number of scalar radical coordinates. -/
theorem radicalEntryDimension_permute (e : Equiv.Perm (Fin B.length)) :
    (B.permute e).radicalEntryDimension = B.radicalEntryDimension := by
  have hB := B.twice_radicalEntryDimension_add_diagonal
  have hA := (B.permute e).twice_radicalEntryDimension_add_diagonal
  have hd : (∑ i : Fin (B.permute e).length, (B.permute e).size i * (B.permute e).size i) =
      ∑ i, B.size i * B.size i := Equiv.sum_comp e (fun i => B.size i * B.size i)
  rw [hd] at hA
  omega

variable (R : Type u) [CommRing R] [MeasurableSpace R]
  [MeasurableSpace (B.unipotentRadical R)]

/-- The radical coordinate measure formed from copies of one scalar measure. -/
def radicalEntryMeasure (μ : Measure R) : Measure (B.unipotentRadical R) :=
  B.radicalCoordinateMeasure R (B.radicalBlockEntryMeasure R μ)

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R] [SecondCountableTopology R] [BorelSpace R]
  [BorelSpace (B.unipotentRadical R)]

/-- Multiplication of scalar patterns with complementary supports sends the product of
their scalar measures to the full radical entry measure. -/
theorem measurePreserving_radicalEntryPattern_mul (P : B.UpperPair → Prop) [DecidablePred P]
    (reverse : Bool) [LocallyCompactSpace R] (μ : Measure R) [SigmaFinite μ]
    [μ.IsAddHaarMeasure] :
    MeasurePreserving
      (fun p : (B.RadicalPatternEntries P → R) × (B.RadicalPatternEntries (fun ij => ¬P ij) → R) =>
        let a := B.radicalPattern R P (B.radicalPatternCurry R P p.1)
        let b := B.radicalPattern R (fun ij => ¬P ij) (B.radicalPatternCurry R (fun ij => ¬P ij) p.2)
        bif reverse then b * a else a * b)
      ((Measure.pi fun _ : B.RadicalPatternEntries P => μ).prod
        (Measure.pi fun _ : B.RadicalPatternEntries (fun ij => ¬P ij) => μ))
      (B.radicalEntryMeasure R μ) := by
  let ν := B.radicalBlockEntryMeasure R μ
  let (ij : B.UpperPair) : SigmaFinite (ν ij) :=
    inferInstanceAs (SigmaFinite (B.radicalBlockEntryMeasure R μ ij))
  let (ij : B.UpperPair) : (ν ij).IsAddLeftInvariant :=
    inferInstanceAs ((B.radicalBlockEntryMeasure R μ ij).IsAddLeftInvariant)
  have hMul := B.measurePreserving_radicalPattern_mul R P reverse ν
  have hLeft := B.measurePreserving_radicalPatternCurry R P μ
  have hRight := B.measurePreserving_radicalPatternCurry R (fun ij => ¬P ij) μ
  have hCurry := hLeft.prod hRight
  have hCompose := hMul.comp hCurry
  simpa only [Function.comp_def, Prod.map, radicalEntryMeasure, radicalCoordinateMeasure, ν]
    using hCompose

/-- For a sigma-finite scalar measure and measurable subring, the mass on the integral
part of the radical is one scalar mass factor per entry. -/
theorem radicalEntryMeasure_integralSubgroup (O : Subring R) (hO : MeasurableSet (O : Set R))
    (μ : Measure R) [SigmaFinite μ] :
    B.radicalEntryMeasure R μ
      {u | u.val.val ∈ GeneralLinearGroup.integralSubgroup (Fin n) O} =
      (μ (O : Set R)) ^ B.radicalEntryDimension := by
  have hblock (ij : B.UpperPair) :
      B.radicalBlockEntryMeasure R μ ij {X | ∀ a b, X a b ∈ O} =
        (μ (O : Set R)) ^ (B.size ij.val.1 * B.size ij.val.2) := by
    let rows := Fin (B.size ij.val.1)
    let cols := Fin (B.size ij.val.2)
    let S : Set (cols → R) := univ.pi (fun _ : cols => (O : Set R))
    have hS : {X : rows → cols → R | ∀ a b, X a b ∈ O} =
        univ.pi (fun _ : rows => S) := by
      ext X
      simp [S, Set.mem_pi]
    have hm : (Measure.pi fun _ : cols => μ) S = (μ (O : Set R)) ^ B.size ij.val.2 := by
      rw [Measure.pi_pi]
      simp [cols]
    unfold radicalBlockEntryMeasure
    change (Measure.pi fun _ : rows => Measure.pi fun _ : cols => μ)
      {X : rows → cols → R | ∀ a b, X a b ∈ O} = _
    rw [hS, Measure.pi_pi]
    simp only [hm, Finset.prod_const, Finset.card_univ, rows, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm (B.size ij.val.2)]
  unfold radicalEntryMeasure
  rw [B.radicalCoordinateMeasure_integralSubgroup R O hO]
  simp_rw [hblock]
  exact Finset.prod_pow_eq_pow_sum _ _ _

end Topology

end Langlands.GeneralLinear.BlockShape
