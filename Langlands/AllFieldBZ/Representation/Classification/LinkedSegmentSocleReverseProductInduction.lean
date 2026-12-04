import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleReverseProductStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentPrecedenceTruncation
import Langlands.AllFieldBZ.Representation.Classification.SegmentInitialTruncationOrder
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductComparison
import Langlands.AllFieldBZ.Representation.Classification.NonjuxtaposedSegmentSocleConstituentLevel
import Langlands.AllFieldBZ.Representation.Classification.UnlinkedSegmentSocleProductIrreducibleStatement
import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHighestDerivativeStatement
import Langlands.Representation.Filtration.FunctorLengthTwoDetection
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! The overlap induction for Zelevinsky's Proposition 4.6. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.AllFieldBZ.Classification

open CategoryTheory LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open SegmentContentShift (lower base_ne_last_twist)

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- A property of the ordered pairs of distinct segments of a datum of length two
follows from the two orders. -/
private theorem forall_ne_of_length_eq_two {n : ℕ} (d : SegmentProductDatum.{uV, uF} T n)
    (h₂ : d.length = 2) (P : Segment.{uV, uF} T → Segment.{uV, uF} T → Prop)
    (h01 : P (d.segments ⟨0, by omega⟩) (d.segments ⟨1, by omega⟩))
    (h10 : P (d.segments ⟨1, by omega⟩) (d.segments ⟨0, by omega⟩)) :
    ∀ i j, i ≠ j → P (d.segments i) (d.segments j) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hne : i ≠ j := fun h => hij (Fin.ext h)
  rcases (by omega : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact h10

/-- The endpoint relation gives juxtaposition on the free twist line. -/
private theorem juxtaposed_of_endpoints
    (hfree : CuspidalIntegralTwistFreeness.{uF,uV} T)
    {Δ Γ : Segment.{uV,uF} T} (h : Γ.base = Δ.last.twist 1) : Δ.IsJuxtaposed Γ := by
  have hp := precedes_of_base_eq_last_twist hfree h
  have hcoord := Δ.hasIntegralCoordinates_self
  have hΓ : Γ.HasIntegralCoordinates Δ.base (Δ.length : ℤ) (Δ.length + Γ.length - 1) := by
    refine ⟨?_, rfl⟩
    rw [h, Segment.last, Segment.member, CuspidalDatum.twist_twist]
    congr 1
    rw [Nat.cast_sub (Nat.one_le_of_lt Δ.length_pos)]
    push_cast
    ring
  refine ⟨hp.1, ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty]
  exact hcoord.support_inter_eq_empty hfree hΓ (by omega)

/-- Strong induction on the ambient rank in Zelevinsky's Proposition 4.6.
The juxtaposed case starts the argument. For overlapping segments,
the highest derivative and the quotient map determine the length-two
filtration. -/
theorem linkedSegmentSocleReverseProductStructure_of
    (hExistence : SegmentSocleExistenceStatement.{uF,uV} F T)
    (hUnlinked : UnlinkedSegmentSocleProductIrreducibleStatement.{uF,uV} F T)
    (hJuxtaposed : JuxtaposedSegmentSocleReverseProductStructure.{uF, uV} F T)
    (hQuotient : LinkedSegmentSocleReverseProductQuotientHom.{uF, uV} F T)
    (hSegment : SegmentSocleDerivativeStatement.{uF,uV})
    (hHighest : SegmentSocleProductHighestDerivativeStatement.{uF,uV} F T) :
    LinkedSegmentSocleReverseProductStructure.{uF, uV} F T := by
  let _ := T.topology
  let := T.valuativeRel
  let := T.localField
  have hfree := cuspidalIntegralTwistFreeness.{uF,uV} T
  obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter F.Carrier
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d h₂ hs hp
  by_cases hj : (d.segments ⟨1, by omega⟩).IsJuxtaposed (d.segments ⟨0, by omega⟩)
  · exact hJuxtaposed n d h₂ hs hp hj
  obtain ⟨hAl, hBl, U, J, hU, hrepl, hp', hrepl', hBr, hUr, hJr, hJU⟩ :=
    Segment.Precedes.truncation hfree hp hj
  -- The segments of `d` and the degree `n`.
  have hdseg : List.ofFn d.segments = [d.segments ⟨0, by omega⟩, d.segments ⟨1, by omega⟩] :=
    (SegmentProductDatum.ofFn_segments_eq_pair d h₂ _ _).2 ⟨rfl, rfl⟩
  have hn : (d.segments ⟨0, by omega⟩).degree + (d.segments ⟨1, by omega⟩).degree = n := by
    have := SegmentProductDatum.sum_map_degree_ofFn d
    rw [hdseg] at this
    simpa using this
  have hUJ : U.degree + J.degree =
      (d.segments ⟨1, by omega⟩).degree + (d.segments ⟨0, by omega⟩).degree := by
    simpa using hrepl.symm.degree_sum hfree hp
  -- The product `ω = ⟨U⟩ × ⟨J⟩`.
  have hlist : ([U, J].map Segment.degree).sum = n := by simp; omega
  let e := SegmentProductDatum.ofSegmentList hExistence [U, J] hlist
  have heseg : List.ofFn e.segments = U :: (some J).toList :=
    SegmentProductDatum.ofFn_segments_ofSegmentList hExistence _ _
  have hes : e.HasSegmentSocles :=
    SegmentProductDatum.hasSegmentSocles_ofSegmentList hExistence _ _
  have hunl : ∀ i j, ¬ (e.segments i).IsLinked (e.segments j) := by
    intro i j hl
    have h₁ : e.segments i ∈ List.ofFn e.segments := List.mem_ofFn.mpr ⟨i, rfl⟩
    have h₂ : e.segments j ∈ List.ofFn e.segments := List.mem_ofFn.mpr ⟨j, rfl⟩
    rw [heseg] at h₁ h₂
    simp only [Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] at hl
    · exact hl.1 subset_rfl
    · exact hl.2.1 hJU
    · exact hl.1 hJU
    · exact hl.1 subset_rfl
  have heirr : e.induced.IsIrreducible := hUnlinked n e hes hunl
  -- The nonzero map from the original product to `ω`.
  obtain ⟨f, hf0⟩ := hQuotient n d h₂ hs hp U (some J) e hrepl heseg hes
  -- The order `λ` of the highest derivative.
  have hk_eq : ∑ i, (d.segments i).rank =
      (d.segments ⟨0, by omega⟩).rank + (d.segments ⟨1, by omega⟩).rank := by
    rw [SegmentProductDatum.sum_rank_eq, hdseg]
    simp
  have hk : ∑ i, (d.segments i).rank ≤ n := by
    rw [hk_eq]
    have h0 := Nat.le_mul_of_pos_left (d.segments ⟨0, by omega⟩).rank
      (d.segments ⟨0, by omega⟩).length_pos
    have h1 := Nat.le_mul_of_pos_left (d.segments ⟨1, by omega⟩).rank
      (d.segments ⟨1, by omega⟩).length_pos
    simp only [Segment.degree] at hn
    omega
  have hkpos : 0 < ∑ i, (d.segments i).rank := by
    rw [hk_eq]
    have := (d.segments ⟨0, by omega⟩).rank_pos
    omega
  have hke : ∑ i, (d.segments i).rank = ∑ i, (e.segments i).rank := by
    rw [hk_eq, SegmentProductDatum.sum_rank_eq e, heseg]
    simp
    omega
  have hN : 0 < n := by
    have := (d.segments ⟨0, by omega⟩).degree_pos
    omega
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hsep : ∀ i j, (d.segments j).base ≠ (d.segments i).last.twist 1 := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact base_ne_last_twist hfree _
    · apply forall_ne_of_length_eq_two d h₂ (fun x y => y.base ≠ x.last.twist 1) _ _ i j hij
      · intro hend
        exact hj ((Segment.isJuxtaposed_comm _ _).mp (juxtaposed_of_endpoints hfree hend))
      · intro hend
        exact hj (juxtaposed_of_endpoints hfree hend)
  have hmono (W₁ W₂ : Subrepresentation d.induced.representation) (h : W₁ < W₂) :=
    nonjuxtaposedSegmentSocleDerivativeStrictMono T hSegment ψ N d hs hsep
      _ ⟨hkpos, hk⟩ rfl h
  -- The highest derivative of `⟨Δ⟩ × ⟨Δ'⟩` is `⟨Δ⁻⟩ × ⟨Δ'⁻⟩`.
  obtain ⟨-, ⟨d', hd'seg, hd's, ⟨φ⟩⟩, -⟩ := hHighest ψ (N + 1) d hs _ hk rfl
  change List.ofFn d'.segments = (List.ofFn d.segments).filterMap lower at hd'seg
  rw [hdseg] at hd'seg
  simp only [List.filterMap_cons, Segment.lower_eq_some _ hBl, Segment.lower_eq_some _ hAl,
    List.filterMap_nil] at hd'seg
  have h₂' : d'.length = 2 := by simpa using congrArg List.length hd'seg
  obtain ⟨hd'0, hd'1⟩ := (SegmentProductDatum.ofFn_segments_eq_pair d' h₂' _ _).1 hd'seg
  -- The induction hypothesis for `⟨Δ⁻⟩ × ⟨Δ'⁻⟩`.
  obtain ⟨U', I', e', hrepl'', he'seg, he's, he'irr, s', hs', -, hgr0, huniq'⟩ :=
    ih _ (by omega) d' h₂' hd's (by rw [hd'0, hd'1]; exact hp')
  rw [hd'0, hd'1] at hrepl''
  obtain ⟨rfl, rfl⟩ := hrepl''.unique hfree hrepl'
  -- The highest derivative of `ω` is `⟨U⁻⟩ × ⟨J⁻⟩`.
  obtain ⟨-, ⟨e'', he''seg, he''s, ⟨θ₀⟩⟩, -⟩ := hHighest ψ (N + 1) e hes _ hk hke
  change List.ofFn e''.segments = (List.ofFn e.segments).filterMap lower at he''seg
  have hTail : [J].filterMap lower = (lower J).toList := by
    cases h : lower J <;> simp [h]
  rw [heseg] at he''seg
  change List.ofFn e''.segments = (U :: [J]).filterMap lower at he''seg
  rw [List.filterMap_cons_some (Segment.lower_eq_some U hU), hTail] at he''seg
  have hLists : List.ofFn e''.segments = List.ofFn e'.segments := he''seg.trans he'seg.symm
  obtain ⟨c⟩ := SegmentProductDatum.nonempty_iso_of_ofFn_segments_eq hLists he''s he's
  -- Transfer the two-factor filtration through the derivative.
  let θ := SmoothRep.equivOfIso (θ₀ ≪≫ c)
  obtain ⟨S, hS0, hS2, hS, hSne⟩ := FunctorLengthTwo.exists_middle_of_equiv
    (SmoothRep.equivOfIso φ) s' hs' huniq' θ hgr0
  have hDY := LengthTwo.isIrreducible_of_equiv θ.symm he'irr
  exact ⟨U, some J, e, hrepl, heseg, hes, heirr,
    FunctorLengthTwo.lengthTwo_of_strictMono _ d.induced e.induced f hf0 heirr
      hmono S hS0
      hS2 hS hDY hSne⟩

end Langlands.AllFieldBZ.Classification
