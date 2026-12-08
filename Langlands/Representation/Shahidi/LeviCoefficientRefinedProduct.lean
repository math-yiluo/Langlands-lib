import Langlands.Representation.RankinSelberg.GroupedLFactorReduction
import Langlands.Representation.Shahidi.LeviCoefficientUnlinked
import Langlands.Representation.Classification.SegmentConstituentRealTwistCompatibilityProof
import Langlands.Representation.Classification.MultisegmentConstituentCharacterTwistCompatibilityProof
import Langlands.Representation.Classification.GenericSegmentProductExhaustionProof
import Langlands.Representation.Classification.TwoSegmentHeadCommutationProof
import Langlands.Representation.Parabolic.FlattenedProductInduction
import Langlands.Representation.RankinSelberg.HighlyRamified.UniverseTransport

/-! # Irreducibility of a separated two-block product -/

noncomputable section

namespace Langlands.Classification

open GeneralLinear Geometric PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField

private theorem segment_support_twist (Δ : (T).Segment.{uV, uF}) (s : ℝ) :
    (Δ.twist s).support = (fun ρ : (T).CuspidalDatum.{uV, uF} => ρ.twist s) '' Δ.support := by
  ext ρ
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Δ.member i, Δ.member_mem_support hi, (Δ.member_twist s i).symm⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, Δ.member_twist s i⟩

private theorem segment_isLinked_twist {Δ Γ : (T).Segment.{uV, uF}} (h : Δ.IsLinked Γ) (s : ℝ) :
    (Δ.twist s).IsLinked (Γ.twist s) := by
  let e (ρ : (T).CuspidalDatum.{uV, uF}) := ρ.twist s
  have he : Function.Injective e := by
    intro a b hab
    have hab' := congrArg (fun ρ : (T).CuspidalDatum.{uV, uF} => ρ.twist (-s)) hab
    simpa only [e, CuspidalDatum.twist_twist, neg_add_cancel, CuspidalDatum.twist_zero] using hab'
  obtain ⟨hΔ, hΓ, D, hD⟩ := h
  refine ⟨?_, ?_, D.twist s, ?_⟩
  · rw [segment_support_twist, segment_support_twist]
    exact fun h => hΔ ((Set.image_subset_image_iff he).mp h)
  · rw [segment_support_twist, segment_support_twist]
    exact fun h => hΓ ((Set.image_subset_image_iff he).mp h)
  · rw [segment_support_twist, segment_support_twist, segment_support_twist, hD, Set.image_union]

private theorem segment_not_isLinked_twist {Δ Γ : (T).Segment.{uV, uF}} (h : ¬ Δ.IsLinked Γ)
    (s : ℝ) : ¬ (Δ.twist s).IsLinked (Γ.twist s) := by
  intro hs
  exact h (by simpa only [Segment.twist_twist, neg_add_cancel, Segment.twist_zero] using
    segment_isLinked_twist hs (-s))

private def realTwistSegmentProduct {N : ℕ} (d : (T).SegmentProductDatum.{uV, uF} N) (s : ℝ) :
    (T).SegmentProductDatum.{uV, uF} N :=
  let χ := Langlands.RankinSelberg.realTwistCharacter F s
  datumCharacterTwist χ.toMonoidHom χ.isOpen_ker d

private theorem realTwistSegmentProduct_hasHeads {N : ℕ}
    (d : (T).SegmentProductDatum.{uV, uF} N) (s : ℝ) (hd : d.HasSegmentHeads) :
    (realTwistSegmentProduct d s).HasSegmentHeads := by
  intro i
  have h := segmentConstituentRealTwistCompatibility.{uF, uV} F T
  exact (h (d.segments i) s (d.blocks i)).2.1.mp (hd i)

set_option maxHeartbeats 1500000 in
private def realTwistSegmentProduct_equiv {N : ℕ} (d : (T).SegmentProductDatum.{uV, uF} N)
    (s : ℝ) : (twist ((T).determinantComplexPower N (s : ℂ)) d.induced.representation).Equiv
      (realTwistSegmentProduct d s).induced.representation := by
  rw [(T).determinantComplexPower_ofReal]
  let χ := Langlands.RankinSelberg.realTwistCharacter F s
  exact datumCharacterTwistInducedEquiv χ.toMonoidHom χ.isOpen_ker d

variable {N : ℕ}

private def flattenSegmentProduct (B : BlockShape N)
    (d : ∀ i : Fin B.length, (T).SegmentProductDatum.{uV, uF} (B.size i)) :
    (T).SegmentProductDatum.{uV, uF} N := by
  let S : BlockRefinement B := fun i => (d i).shape
  let C := B.flatten S
  let e := (B.flattenBlockEquiv S).symm
  exact
    { length := C.length
      segments := fun k => (d (e k).1).segments (e k).2
      degree_sum := C.sum_eq
      blocks := fun k => (d (e k).1).blocks (e k).2 }

set_option maxHeartbeats 1500000 in
/-- When all pairs of segment heads in the refinement have unlinked segments,
the outer normalized product of the inner inductions is irreducible. -/
theorem isIrreducible_of_flattenedSegmentHeads (B : BlockShape N)
    (d : ∀ i : Fin B.length, (T).SegmentProductDatum.{uV, uF} (B.size i))
    (hn : 0 < N) (hd : ∀ i, (d i).HasSegmentHeads)
    (hlink : ∀ (i j : Fin B.length) (k : Fin (d i).length) (l : Fin (d j).length),
      ¬ ((d i).segments k).IsLinked ((d j).segments l)) :
    ((T).normalizedProductInduced B (V := fun i => (d i).induced)
      (fun i => (d i).induced.representation)).IsIrreducible := by
  let S : BlockRefinement B := fun i => (d i).shape
  let C := flattenSegmentProduct B d
  let e := (B.flattenBlockEquiv S).symm
  have hC : C.HasSegmentHeads := fun k => hd (e k).1 (e k).2
  have hu : C.multisegment.IsUnlinked :=
    multisegment_isUnlinked_of_pairwise C (fun k l => hlink (e k).1 (e l).1 (e k).2 (e l).2)
  have hI : C.induced.IsIrreducible := by
    cases N with
    | zero => omega
    | succ k => exact (segmentHeadProductIrreducibility.{uF, uV} F T k C hC).mpr hu
  let eInd : Representation.Equiv C.induced.representation
      ((T).normalizedProductInduced B (V := fun i => (d i).induced)
        (fun i => (d i).induced.representation)) :=
    Parabolic.flattenedProductInducedEquiv F T B S (fun i j => (d i).blocks j)
  exact (Weil.IsomorphismInvariance.irreducible_iff eInd).mp hI

end Langlands.Classification

namespace Langlands.Shahidi

open GeneralLinear Classification HarmonicAnalysis Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

variable (m n : ℕ)
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => swappedTwoBlocks (m + 1) (n + 1) ha hb

private theorem segmentProduct_segs_unlinked {N : ℕ} (d : (T).SegmentProductDatum.{uV, uF} N)
    (hd : d.multisegment.IsUnlinked) (i j : Fin d.length) :
    ¬ (d.segments i).IsLinked (d.segments j) :=
  hd _ (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    _ (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))

set_option maxHeartbeats 3500000 in
/-- The balanced target of a pair of generic representations is irreducible
at a real parameter beyond any prescribed bound. -/
theorem exists_irreducible_shahidiTarget (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation) (c : ℝ) :
    ∃ x : ℝ, c < x ∧
      ((T).shahidiTarget ha hb (x : ℂ) A.representation B.representation).IsIrreducible := by
  let eA₀ := RankinSelberg.HighlyRamified.uliftRepresentationEquiv.{uF, uV, uF} A.representation
  let eB₀ := RankinSelberg.HighlyRamified.uliftRepresentationEquiv.{uF, uV, uF} B.representation
  let A' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier) :=
    SmoothRep.of _ (isSmooth_of_surjective eA₀.toIntertwiningMap eA₀.toLinearEquiv.surjective A.isSmooth)
  let B' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier) :=
    SmoothRep.of _ (isSmooth_of_surjective eB₀.toIntertwiningMap eB₀.toLinearEquiv.surjective B.isSmooth)
  let eA : A.representation.Equiv A'.representation := eA₀
  let eB : B.representation.Equiv B'.representation := eB₀
  have hEx := genericSegmentProductExhaustion.{uF, uV} T
  obtain ⟨dA, hAhead, hAu, ⟨iA⟩⟩ := (hEx ψ m A').mp ((isGeneric_iff_of_equiv ψ m eA).mp hA)
  obtain ⟨dB, hBhead, hBu, ⟨iB⟩⟩ := (hEx ψ n B').mp ((isGeneric_iff_of_equiv ψ n eB).mp hB)
  obtain ⟨x, hx, hu⟩ := exists_oppositeTwists_unlinked T dA.segments dB.segments c
  let uA := realTwistSegmentProduct dA (x / 2)
  let uB := realTwistSegmentProduct dB (-(x / 2))
  let d : ∀ i : Fin (D).length, (T).SegmentProductDatum.{max uF uV, uF} ((D).size i) :=
    Fin.cases uB (Fin.cases uA finZeroElim)
  have hd (i : Fin (D).length) : (d i).HasSegmentHeads := by
    fin_cases i
    · exact realTwistSegmentProduct_hasHeads dB (-(x / 2)) hBhead
    · exact realTwistSegmentProduct_hasHeads dA (x / 2) hAhead
  have hlink (i j : Fin (D).length) :
      ∀ k l, ¬ ((d i).segments k).IsLinked ((d j).segments l) := by
    fin_cases i <;> fin_cases j
    · exact fun k l => segment_not_isLinked_twist (segmentProduct_segs_unlinked dB hBu k l) (-(x / 2))
    · exact fun k l h => hu l k h.symm
    · exact hu
    · exact fun k l => segment_not_isLinked_twist (segmentProduct_segs_unlinked dA hAu k l) (x / 2)
  have hirr := isIrreducible_of_flattenedSegmentHeads D d (by omega) hd hlink
  have hneg : ((-(x / 2) : ℝ) : ℂ) = -(x : ℂ) / 2 := by push_cast; ring
  have hpos : ((x / 2 : ℝ) : ℂ) = -(-(x : ℂ) / 2) := by push_cast; ring
  have eAt : (twist ((T).determinantComplexPower (m + 1) ((x / 2 : ℝ) : ℂ))
      A.representation).Equiv uA.induced.representation :=
    (twistEquiv _ (eA.trans (SmoothRep.equivOfIso iA))).trans (realTwistSegmentProduct_equiv dA (x / 2))
  have eBt : (twist ((T).determinantComplexPower (n + 1) ((-(x / 2) : ℝ) : ℂ))
      B.representation).Equiv uB.induced.representation :=
    (twistEquiv _ (eB.trans (SmoothRep.equivOfIso iB))).trans
      (realTwistSegmentProduct_equiv dB (-(x / 2)))
  have eBbalanced : (twist ((T).determinantComplexPower (n + 1) (-(x : ℂ) / 2))
      B.representation).Equiv uB.induced.representation := by
    rw [← hneg]
    exact eBt
  have eAbalanced : (twist ((T).determinantComplexPower (m + 1) (-(-(x : ℂ) / 2)))
      A.representation).Equiv uA.induced.representation := by
    rw [← hpos]
    exact eAt
  let eParts (i : Fin (D).length) :
      ((T).shahidiTwistedPair (-(x : ℂ)) B.representation A.representation i).Equiv
        (d i).induced.representation :=
    Fin.cases eBbalanced (Fin.cases eAbalanced finZeroElim) i
  exact ⟨x, hx, (Weil.IsomorphismInvariance.irreducible_iff
    ((T).normalizedProductInducedEquiv D eParts)).mpr hirr⟩

end Langlands.Shahidi
