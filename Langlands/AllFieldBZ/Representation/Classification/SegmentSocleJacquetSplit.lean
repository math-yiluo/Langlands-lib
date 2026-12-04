import Langlands.AllFieldBZ.Representation.Classification.SegmentBinarySplit
import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentJacquetStatement

/-! The actual upper Jacquet module of a segment socle at a two-block split. -/

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private theorem segment_eq_of_base_length {A B : Segment.{uV,uF} T}
    (hBase : A.base = B.base) (hLen : A.length = B.length) : A = B := by
  cases A
  cases B
  cases hBase
  cases hLen
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Place the two segment factors in the initial and terminal blocks of the split. -/
def segmentSplitFactors (Δ : Segment.{uV,uF} T)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    (A : letI := T.topology;
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (Δ.initial q hq).degree F.Carrier))
    (B : letI := T.topology;
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (Δ.terminal q hqm).degree F.Carrier)) :
    letI := T.topology
    ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear ((Δ.splitShape q hq hqm).size i) F.Carrier) :=
  letI := T.topology
  Fin.cases (motive := fun i : Fin 2 =>
    SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear ((Δ.splitShape q hq hqm).size i) F.Carrier))
    A (fun _ => B)

set_option backward.isDefEq.respectTransparency.types false in
/-- The upper Jacquet module at the chosen two-block cut is the actual
external tensor product of the initial and terminal socles. -/
theorem segmentSocleJacquetSplit
    (hDiv : DivisibleBlockSegmentJacquetStatement.{uF,uV} F T)
    (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology;
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentSocle Δ π) (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length) :
    letI := T.topology
    ∃ (A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (Δ.initial q hq).degree F.Carrier))
      (B : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (Δ.terminal q hqm).degree F.Carrier)),
      T.IsSegmentSocle (Δ.initial q hq) A ∧ T.IsSegmentSocle (Δ.terminal q hqm) B ∧
      Nonempty (((T.normalizedJacquetFunctor (Δ.splitShape q hq hqm)).obj π).representation.Equiv
        (FiniteTensor.externalSmoothObject
          (segmentSplitFactors T Δ q hq hqm A B)).representation) := by
  let _ := T.topology
  let C := Δ.splitShape q hq hqm
  have hDivisibility : ∀ i, Δ.rank ∣ C.size i := by
    intro i
    fin_cases i
    · exact dvd_mul_left Δ.rank q
    · exact dvd_mul_left Δ.rank (Δ.length - q)
  obtain ⟨Γ, hd, σ, hF, ⟨e⟩⟩ := (hDiv Δ π C hDivisibility).1 hπ
  let cuts : Fin 2 → Segment.{uV,uF} T := Fin.cases (Δ.initial q hq) (fun _ => Δ.terminal q hqm)
  have hlen0 : (Γ (0 : Fin 2)).length = q := by
    have h := (hF (0 : Fin 2)).1
    change (Γ (0 : Fin 2)).length = (q * Δ.rank) / Δ.rank at h
    simpa only [Nat.mul_div_cancel _ Δ.rank_pos] using h
  have hlen1 : (Γ (1 : Fin 2)).length = Δ.length - q := by
    have h := (hF (1 : Fin 2)).1
    change (Γ (1 : Fin 2)).length = ((Δ.length - q) * Δ.rank) / Δ.rank at h
    simpa only [Nat.mul_div_cancel _ Δ.rank_pos] using h
  have hbase0 : (Γ (0 : Fin 2)).base = Δ.base := by
    have h := (hF (0 : Fin 2)).2.1
    change (Γ (0 : Fin 2)).base = Δ.member (∑ i : Fin 2 with i < 0, C.size i / Δ.rank) at h
    simpa [Segment.member] using h
  have hbase1 : (Γ (1 : Fin 2)).base = Δ.member q := by
    have h := (hF (1 : Fin 2)).2.1
    change (Γ (1 : Fin 2)).base = Δ.member (∑ i : Fin 2 with i < 1, C.size i / Δ.rank) at h
    rw [Finset.sum_filter, Fin.sum_univ_two] at h
    change (Γ (1 : Fin 2)).base = Δ.member ((q * Δ.rank) / Δ.rank + 0) at h
    simpa only [Nat.add_zero, Nat.mul_div_cancel _ Δ.rank_pos] using h
  have hg : Γ = cuts := by
    funext i
    fin_cases i
    · exact segment_eq_of_base_length T hbase0 hlen0
    · exact segment_eq_of_base_length T hbase1 hlen1
  subst Γ
  refine ⟨σ (0 : Fin 2), σ (1 : Fin 2), ?_, ?_, ?_⟩
  · exact (hF (0 : Fin 2)).2.2
  · exact (hF (1 : Fin 2)).2.2
  let σ' : (i : Fin C.length) → SmoothRep.{0,uF,max uF uV} ℂ
      (GeneralLinear (C.size i) F.Carrier) :=
    segmentSplitFactors T Δ q hq hqm (σ (0 : Fin 2)) (σ (1 : Fin 2))
  have hσ : σ = σ' := by
    funext i
    fin_cases i <;> rfl
  change Nonempty (((T.normalizedJacquetFunctor C).obj π).representation.Equiv
    (FiniteTensor.externalSmoothObject σ').representation)
  rw [← hσ]
  exact ⟨e⟩

end Langlands.AllFieldBZ.Classification
