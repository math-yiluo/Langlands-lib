import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairOuterKernel
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages
import Langlands.Representation.Shahidi.JacquetStagesFactorEvaluation

/-!
# Induction of the outer kernel with the shorter Speh block

In the residue argument of Mœglin–Waldspurger I.6.2, the outer kernel is an
induction of special segment heads, with the same twist on each head. Induction
in stages joins those heads to the shorter Speh block in the order required by
the residue-image statement.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

private def twistedResidueDatum (c : ℂ) {m : ℕ}
    (d : F.canonicalTopologicalData.SegmentProductDatum.{max uF uV, uF} m) :
    F.canonicalTopologicalData.SegmentProductDatum.{max uF uV, uF} m where
  length := d.length
  segments i := complexTwistSegment F.canonicalTopologicalData c (d.segments i)
  degree_sum := d.degree_sum
  blocks := twistedBlocks F.canonicalTopologicalData d.shape d.blocks (fun _ => c)

private theorem twistedResidueDatum_hasHeads (c : ℂ) {m : ℕ}
    {d : F.canonicalTopologicalData.SegmentProductDatum.{max uF uV, uF} m}
    (hd : d.HasSegmentHeads) : (twistedResidueDatum F c d).HasSegmentHeads :=
  fun i => isSegmentHead_complexTwistSegment F.canonicalTopologicalData
    (d.segments i) (d.blocks i) (hd i) c

section

variable {m q N : ℕ} (hm : 0 < m) (hq : 0 < q) (hN : m + q = N)

local notation "T" => F.canonicalTopologicalData
local notation "D" => spehDiscreteResidueBoundaryShape m q hm hq hN
private local instance : TopologicalSpace F.Carrier := (T).topology

private def spectatorRefinement (B : BlockShape m) : BlockRefinement D :=
  Fin.cases (motive := fun i => BlockShape ((D).size i)) B
    (Fin.cases (motive := fun i : Fin 1 => BlockShape ((D).size i.succ))
      (oneBlock q hq) finZeroElim)

private def spectatorRefinementBlocks
    (d : (T).SegmentProductDatum.{max uF uV, uF} m)
    (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear q F.Carrier)) :
    ∀ i, Blocks.{uF, max uF uV} T (spectatorRefinement hm hq hN d.shape i) :=
  Fin.cases (motive := fun i => Blocks.{uF, max uF uV} T
    (spectatorRefinement hm hq hN d.shape i)) d.blocks
    (Fin.cases (motive := fun i : Fin 1 => Blocks.{uF, max uF uV} T
      (spectatorRefinement hm hq hN d.shape i.succ)) (fun _ => S) finZeroElim)

private def spectatorRefinementParameter
    (d : (T).SegmentProductDatum.{max uF uV, uF} m) (c w : ℂ) :
    ∀ i, Fin (spectatorRefinement hm hq hN d.shape i).length → ℂ :=
  fun i _ => if i = 0 then c else w

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 9000000 in
private def spectatorRefinementEquiv
    (d : (T).SegmentProductDatum.{max uF uV, uF} m)
    (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear q F.Carrier)) (c w : ℂ) :
    let R := spectatorRefinement hm hq hN d.shape
    let δ := spectatorRefinementBlocks F hm hq hN d S
    let v := spectatorRefinementParameter F hm hq hN d c w
    (induced T ((D).flatten R) (Parabolic.flattenedSmoothFamily F T D R δ)
      (flatParameter D R v)).representation.Equiv
      (induced T D (Parabolic.pairSmoothFamily T (twistedResidueDatum F c d).induced
        (S.twist ((T).determinantComplexPower q w) ((T).isOpen_ker_determinantComplexPower q w)))
        0).representation := by
  intro R δ v
  let C := S.twist ((T).determinantComplexPower q w) ((T).isOpen_ker_determinantComplexPower q w)
  let A := Parabolic.pairSmoothFamily T (twistedResidueDatum F c d).induced C
  let I := innerBlocks T D R δ v
  have hE (i : Fin 2) : (I i).representation.Equiv (A i).representation := by
    refine Fin.cases (motive := fun j =>
      (I j).representation.Equiv (A j).representation) ?_ ?_ i
    · exact Representation.Equiv.refl _
    · refine fun j => Fin.cases (motive := fun k : Fin 1 =>
        (I k.succ).representation.Equiv (A k.succ).representation)
        ?_ (fun h => Fin.elim0 h) j
      let j : Fin 2 := (0 : Fin 1).succ
      have hI : I j = induced T (oneBlock q hq) (fun _ => S) (fun _ => w) := rfl
      have hA : A j = C := rfl
      change (I j).representation.Equiv (A j).representation
      rw [hI, hA, induced, (T).normalizedProductInductionFunctor_obj]
      exact Shahidi.oneBlockInductionEquiv T hq C.representation C.isSmooth
  let E : (induced T D I 0).representation.Equiv (induced T D A 0).representation :=
    (T).normalizedProductInducedEquiv D fun i =>
      (zeroTwistEquiv T I i).trans ((hE i).trans (zeroTwistEquiv T A i).symm)
  exact (coarseStagesEquiv T D R δ v).symm.trans E

end

set_option maxHeartbeats 3200000 in
/-- The displayed residue inducing data can be chosen to realize the product of
the twisted union and optional intersection heads with the twisted shorter Speh block. -/
def SpehDiscretePairResidueInductionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n)
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (a : ℕ) (s : Fin 2 → ℂ)
    (S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((a + 1) * n) F.Carrier)),
    Δ.degree = n → Δ'.degree = n' → Δ'.rank = Δ.rank → a + 1 ≤ min Δ.length Δ'.length →
    IsSpehBlock F ψ ν hn δ a S →
    ∀ {N : ℕ} (hN : (n + n') + (a + 1) * n = N),
    let T := F.canonicalTopologicalData
    let c := s 0 + ((a : ℂ) + 1) / 2
    let w := c - (a : ℂ) / 2
    let D := spehDiscreteResidueBoundaryShape (n + n') ((a + 1) * n)
      (Nat.add_pos_left hn n') (Nat.mul_pos a.succ_pos hn) hN
    ∃ (e : T.SegmentProductDatum.{max uF uV, uF} (n + n'))
      (B : BlockShape N) (K : Blocks.{uF, max uF uV} T B) (u : Fin B.length → ℂ),
      e.multisegment = (↑(complexTwistSegment T c (spehDiscreteResidueUnion Δ Δ' a) ::
        ((spehDiscreteResidueOptionalIntersection F Δ Δ' a).map
          (complexTwistSegment T c)).toList) : T.Multisegment.{max uF uV, uF}) ∧
      e.HasSegmentHeads ∧ IsSpehDiscretePairResidueImage.{uF, uV} F ψ ν hn δ Δ Δ' a s B K u ∧
      letI := T.topology
      Nonempty ((induced T B K u).representation.Equiv
        (induced T D (Parabolic.pairSmoothFamily T e.induced
          (S.twist (T.determinantComplexPower ((a + 1) * n) w)
            (T.isOpen_ker_determinantComplexPower ((a + 1) * n) w))) 0).representation)

set_option maxHeartbeats 5000000 in
theorem spehDiscretePairResidueInduction : SpehDiscretePairResidueInductionStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn δ Δ Δ' a s S hΔ hΔ' hRank hle hS N hN T c w D
  let := T.topology
  let hm := Nat.add_pos_left hn n'
  let hq := Nat.mul_pos a.succ_pos hn
  let U := spehDiscreteResidueUnion Δ Δ' a
  obtain ⟨Urep, hU, _⟩ := Classification.segmentSpecialConstituentExistence F T U
  rcases hle.eq_or_lt with heq | hlt
  · have hUd := spehDiscreteResidueUnion_degree_of_boundary Δ Δ' a hRank heq.symm
    rw [hΔ, hΔ'] at hUd
    let d : T.SegmentProductDatum.{max uF uV, uF} (n + n') :=
      { length := 1, segments := fun _ => U, degree_sum := by simpa using hUd,
        blocks := fun _ => Urep }
    let e := twistedResidueDatum F c d
    let R := spectatorRefinement hm hq hN d.shape
    let A := spectatorRefinementBlocks F hm hq hN d S
    let v := spectatorRefinementParameter F hm hq hN d c w
    let K := Parabolic.flattenedSmoothFamily F T D R A
    let u := flatParameter D R v
    refine ⟨e, D.flatten R, K, u, ?_, twistedResidueDatum_hasHeads F c (fun _ => hU), ?_,
      ⟨spectatorRefinementEquiv F hm hq hN d S c w⟩⟩
    · have hnone : spehDiscreteResidueOptionalIntersection F Δ Δ' a = none :=
        dite_eq_right (not_lt_of_ge heq.ge)
      rw [hnone]
      change (List.ofFn (fun _ : Fin 1 => complexTwistSegment T c U) :
        Multiset (T.Segment.{max uF uV, uF})) = _
      simp [U]
    · exact Or.inl ⟨heq.symm, rfl, ⟨rfl, hU⟩, ⟨rfl, hS⟩, rfl, rfl⟩
  · let J := spehDiscreteResidueIntersection Δ Δ' a hlt
    obtain ⟨Jrep, hJ, _⟩ := Classification.segmentSpecialConstituentExistence F T J
    have hJU := spehDiscreteResidueDegrees_of_overlap Δ Δ' a hRank hlt
    rw [hΔ, hΔ'] at hJU
    let d : T.SegmentProductDatum.{max uF uV, uF} (n + n') :=
      { length := 2, segments := ![J, U], degree_sum := by simpa only
          [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hJU,
        blocks := Fin.cases Jrep (Fin.cases Urep finZeroElim) }
    let e := twistedResidueDatum F c d
    let R := spectatorRefinement hm hq hN d.shape
    let A := spectatorRefinementBlocks F hm hq hN d S
    let v := spectatorRefinementParameter F hm hq hN d c w
    let K := Parabolic.flattenedSmoothFamily F T D R A
    let u := flatParameter D R v
    have hheads : d.HasSegmentHeads := by
      intro i
      fin_cases i
      · exact hJ
      · exact hU
    refine ⟨e, D.flatten R, K, u, ?_, twistedResidueDatum_hasHeads F c hheads, ?_,
      ⟨spectatorRefinementEquiv F hm hq hN d S c w⟩⟩
    · rw [show spehDiscreteResidueOptionalIntersection F Δ Δ' a = some J from dite_eq_left hlt]
      change (List.ofFn (fun i : Fin 2 => complexTwistSegment T c (![J, U] i)) :
        Multiset (T.Segment.{max uF uV, uF})) = _
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      change (↑[complexTwistSegment T c J, complexTwistSegment T c U] :
        Multiset (T.Segment.{max uF uV, uF})) = ↑[complexTwistSegment T c U, complexTwistSegment T c J]
      exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ [])
    · exact Or.inr ⟨hlt, rfl, ⟨rfl, hJ⟩, ⟨rfl, hU⟩, ⟨rfl, hS⟩, rfl, rfl, rfl⟩

end Langlands.NormalizedIntertwining
