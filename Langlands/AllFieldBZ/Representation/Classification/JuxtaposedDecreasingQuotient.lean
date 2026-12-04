import Langlands.AllFieldBZ.Representation.Classification.SegmentDecreasingBlockQuotient
import Langlands.AllFieldBZ.Representation.Classification.SegmentPrecedenceTruncation
import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductSocleProof
import Langlands.Representation.Classification.RegularLanglandsHeadReduction
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! Actual quotients for two juxtaposed segment socles. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification.QuotientHom

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open DivisibleBlockSegmentJacquet
open Langlands.Classification (IsIrreducibleHead)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The endpoints of an actual union with empty intersection give the cut
position in the common integral cuspidal line. -/
theorem juxtaposed_union_coordinates {A B U : Segment.{uV,uF} T}
    (hp : A.Precedes B) (hs : A.IsUnionIntersectionReplacement B U none) :
    U.base = A.base ∧ U.member A.length = B.base ∧
      U.length = B.length + A.length ∧ A.rank = U.rank ∧ B.rank = U.rank := by
  have hfree := cuspidalIntegralTwistFreeness.{uF,uV} T
  obtain ⟨ρ, a, b, c, d, hA, hB, ⟨hac, hcb, _⟩, hU, _⟩ := hs.coordinates hfree hp
  have hbc : b < c := by
    by_contra! hle
    have hm : ρ.twist (c : ℝ) ∈ A.support ∩ B.support :=
      ⟨(hA.twist_mem_support_iff hfree).2 ⟨hac.le, hle⟩,
       (hB.twist_mem_support_iff hfree).2 ⟨le_rfl, hB.lower_le_upper⟩⟩
    exact (Set.notMem_empty _) (hs.2 ▸ hm)
  have hlen := hs.length_sum hfree hp
  simp only [Option.toList_none, List.map_nil, List.sum_nil, Nat.add_zero] at hlen
  refine ⟨hU.1.trans hA.1.symm, ?_, by omega, hA.rank_eq.trans hU.rank_eq.symm,
    hB.rank_eq.trans hU.rank_eq.symm⟩
  change U.base.twist (A.length : ℝ) = B.base
  rw [hU.1, hB.1, CuspidalDatum.twist_twist]
  have := hA.2
  have hx : (A.length : ℤ) + a = c := by omega
  exact congrArg ρ.twist (by exact_mod_cast hx)

/-- The base and length determine a segment, since positivity is a proposition. -/
theorem eq_of_base_length {A B : Segment.{uV,uF} T}
    (hBase : A.base = B.base) (hLen : A.length = B.length) : A = B := by
  cases A
  cases B
  cases hBase
  cases hLen
  rfl

private theorem socle_cast_of_segment_eq {A B : Segment.{uV,uF} T}
    (h : A = B) (hd : B.degree = A.degree)
    (σ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear B.degree F.Carrier))
    (hσ : T.IsSegmentSocle B σ) : T.IsSegmentSocle A (hd ▸ σ) := by
  subst B
  exact hσ

private theorem subsegment_eq_of_juxtaposed
    (U : Segment.{uV,uF} T) (C : BlockShape U.degree) (hC : C.length = 2)
    (segments : Fin C.length → Segment.{uV,uF} T)
    (hsize : ∀ i, C.size i = (segments i).degree)
    (hp : (segments ⟨1, by omega⟩).Precedes (segments ⟨0, by omega⟩))
    (hs : (segments ⟨1, by omega⟩).IsUnionIntersectionReplacement
      (segments ⟨0, by omega⟩) U none)
    (hdiv : ∀ i, U.rank ∣ C.size i) :
    ∀ i, subsegment T true U C hdiv i = segments i := by
  obtain ⟨m, size, hpos, hsum⟩ := C
  change m = 2 at hC
  subst m
  let C : BlockShape U.degree := ⟨2, size, hpos, hsum⟩
  change ∀ i, subsegment T true U C hdiv i = segments i
  let A := segments (1 : Fin 2)
  let B := segments (0 : Fin 2)
  obtain ⟨hbase, hmember, hlen, hrA, hrB⟩ :=
    juxtaposed_union_coordinates T (A := A) (B := B) hp hs
  have hcounts0 : C.size (0 : Fin 2) / U.rank = B.length := by
    change size (0 : Fin 2) / U.rank = B.length
    have hz : size (0 : Fin 2) = B.length * B.rank := hsize (0 : Fin 2)
    rw [hz, hrB, Nat.mul_div_cancel _ U.rank_pos]
  have hcounts1 : C.size (1 : Fin 2) / U.rank = A.length := by
    change size (1 : Fin 2) / U.rank = A.length
    have hz : size (1 : Fin 2) = A.length * A.rank := hsize (1 : Fin 2)
    rw [hz, hrA, Nat.mul_div_cancel _ U.rank_pos]
  have hstart0 : subsegmentStart true C (0 : Fin 2) = A.length := by
    change U.length - (∑ j : Fin 2 with j < 0, C.size j / U.rank) -
      C.size (0 : Fin 2) / U.rank = A.length
    simp only [not_lt_zero, Finset.filter_false, Finset.sum_empty, Nat.sub_zero, hcounts0]
    omega
  have hstart1 : subsegmentStart true C (1 : Fin 2) = 0 := by
    change U.length - (∑ j : Fin 2 with j < 1, C.size j / U.rank) -
      C.size (1 : Fin 2) / U.rank = 0
    rw [Finset.sum_filter, Fin.sum_univ_two]
    change U.length - (C.size (0 : Fin 2) / U.rank + 0) - C.size (1 : Fin 2) / U.rank = 0
    rw [hcounts0, hcounts1]
    omega
  intro i
  fin_cases i
  · apply eq_of_base_length T (hLen := hcounts0)
    change U.member (subsegmentStart true C (0 : Fin 2)) = B.base
    rw [hstart0, hmember]
  · apply eq_of_base_length T (hLen := hcounts1)
    change U.member (subsegmentStart true C (1 : Fin 2)) = A.base
    rw [hstart1, U.member_zero, hbase]

/-- A juxtaposed product in reverse order is an actual quotient of the
single decreasing induction for its union. -/
theorem exists_surjection_from_decreasing_union
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (U : Segment.{uV,uF} T) (d : SegmentProductDatum.{uV,uF} T U.degree) (h₂ : d.length = 2)
    (hd : d.HasSegmentSocles)
    (hp : (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩))
    (hs : (d.segments ⟨1, by omega⟩).IsUnionIntersectionReplacement
      (d.segments ⟨0, by omega⟩) U none)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := U.rank))
    (hA : U.base.IsRepresentedBy A) :
    letI := T.topology
    ∃ q : (orderedSegmentInduced T true U A).representation.IntertwiningMap
      d.induced.representation, Function.Surjective q := by
  let _ := T.topology
  obtain ⟨_, _, _, hA', hB'⟩ := juxtaposed_union_coordinates T hp hs
  have hdiv : ∀ i, U.rank ∣ d.shape.size i := by
    intro i
    have hr : (d.segments i).rank = U.rank := by
      have hi' : i.val < d.length := i.isLt
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with hi | hi
      · exact (congrArg (fun j => (d.segments j).rank) (Fin.ext hi)).trans hB'
      · exact (congrArg (fun j => (d.segments j).rank) (Fin.ext hi)).trans hA'
    change U.rank ∣ (d.segments i).length * (d.segments i).rank
    rw [hr]
    exact dvd_mul_left _ _
  have hsub := subsegment_eq_of_juxtaposed T U d.shape h₂ d.segments (fun _ => rfl) hp hs hdiv
  have hσ : ∀ i, T.IsSegmentSocle (subsegment T true U d.shape hdiv i)
      ((subsegment_degree T true U d.shape hdiv i).symm ▸ d.blocks i) := fun i =>
    socle_cast_of_segment_eq T (hsub i) (subsegment_degree T true U d.shape hdiv i).symm
      (d.blocks i) (hd i)
  exact segmentInducedDown_surjective_to_blockSocles T hOpp U A hA d.shape hdiv d.blocks hσ

/-- Every supplied socle of the union receives a surjection from the reverse
juxtaposed product. -/
theorem exists_surjection_to_juxtaposed_union
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (U : Segment.{uV,uF} T) (d : SegmentProductDatum.{uV,uF} T U.degree) (h₂ : d.length = 2)
    (hd : d.HasSegmentSocles)
    (hp : (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩))
    (hs : (d.segments ⟨1, by omega⟩).IsUnionIntersectionReplacement
      (d.segments ⟨0, by omega⟩) U none)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear U.degree F.Carrier))
    (hπ : T.IsSegmentSocle U π) :
    letI := T.topology
    ∃ q : d.induced.representation.IntertwiningMap π.representation, Function.Surjective q := by
  let _ := T.topology
  obtain ⟨A, hA, hAs⟩ := hπ
  have hsoc : T.IsSegmentSocle U π := ⟨A, hA, hAs⟩
  obtain ⟨f, hf⟩ := exists_surjection_from_decreasing_union T hOpp U d h₂ hd hp hs A hA
  let _ : Nontrivial d.induced := segmentSocleProduct_nontrivial T d hd
  have hfin : d.induced.HasFiniteLength := segmentSocleProduct_isFiniteLength T U.degree_pos d hd
  obtain ⟨π', hπ', g, hg⟩ :=
    Langlands.RegularHeadExistence.exists_irreducibleQuotient_of_finiteLength d.induced hfin
  have hhead : IsIrreducibleHead (orderedSegmentInduced T true U A).representation π.representation :=
    (hOpp U A hA π).1.mp hsoc
  obtain ⟨e⟩ := hhead.nonempty_equiv_of_quotient_of_surjective f hf hπ' g hg
  exact ⟨e.toIntertwiningMap.comp g, e.surjective.comp hg⟩

end Langlands.AllFieldBZ.Classification.QuotientHom
