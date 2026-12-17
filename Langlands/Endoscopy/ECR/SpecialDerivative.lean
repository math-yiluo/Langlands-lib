import Langlands.Representation.Aubert.GradedDerivative
import Langlands.Representation.Classification.SegmentHeadJacquetProof
import Langlands.Representation.Classification.SegmentHeadTopDerivative

/-! # All Bernstein–Zelevinsky derivatives of a special quotient in the graded group -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Classification Classification.SegmentSocleDerivativesProof
open GeneralLinear PadicField.TopologicalData Derivative SmoothRep.FiniteLengthGrothendieckGroup
universe v w

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{v} p) (T : E.TopologicalData)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    (Δ : T.Segment.{max v w,v})

/-- The terminal segment after removing `q` members at the base, with the
rank-zero unit for a full deletion and zero for excess order. -/
def specialTailClass (q : ℕ) : GradedGrothendieckGroup.{v,w} E T :=
  letI := T.topology
  if h : q < Δ.length then gradedSegmentSpecial E T (Δ.terminal q h)
  else if q = Δ.length then gradedUnit E T else 0

local notation "D" => derivativeComponent E T ψ Δ.degree
local notation "c" => segmentSpecialClass E T Δ
local notation "π" => segmentSpecialObject E T Δ

private theorem cast_finite {a b : ℕ} (h : a = b) : letI := T.topology
    ∀ X : SmoothRep.{0,v,max v w} ℂ (GeneralLinear a E.Carrier), X.HasFiniteLength →
      ((generalLinearRankCast T h).obj X).HasFiniteLength := by
  subst h
  exact fun _ hf => hf

theorem specialDerivative_cut (q : ℕ) (h : 0 < q) (hl : q < Δ.length) :
    letI := T.topology
    D (q * Δ.rank) c = gradedSegmentSpecial E T (Δ.terminal q hl) := by
  let := T.topology
  have he := Δ.terminal_degree_add_initial_degree q h hl
  have hk : (Δ.initial q h).degree ≤ Δ.degree := by omega
  have hc : Δ.degree - (Δ.initial q h).degree = (Δ.terminal q hl).degree := by omega
  obtain ⟨A,B,hA,hB,hJ⟩ := (segmentHeadJacquetFormula.{v,max v w} E T Δ π
    (segmentSpecialObject_spec E T Δ)).2 q h hl
  have ht : Module.finrank ℂ ((topDerivative T ψ (Δ.initial q h).degree).obj B) = 1 := by
    rw [topDerivative_eq,CategoryTheory.Functor.comp_obj,
      TwoSupercuspidalPartialDerivatives.finrank_rankCast]
    exact (segmentHeadTopDerivativeLineEquiv T ψ _ B hB).finrank_eq.trans (Module.finrank_self ℂ)
  obtain ⟨e⟩ := nonempty_derivative_equiv_first T ψ (Δ.terminal q hl).degree_pos
    (Δ.initial q h).degree_pos he hk hc π A B hJ ht
  have hf := generalLinearDerivative_preservesFiniteLength.{v,w} E T ψ _ _ hk π
    (segmentSpecialObject_hasFiniteLength E T Δ)
  have hg := cast_finite E T hc _ hf
  have hi : A.HasFiniteLength := SmoothRep.hasFiniteLength_of_isIrreducible hA.isIrreducible
  change D (Δ.initial q h).degree c = _
  rw [derivativeComponent_of_le E T ψ hk,segmentSpecialClass,finiteLengthClass,
    derivativeK0_ofRepresentation, ← gradedInclusion_generalLinearRankCast E T hc _ hf hg,
    gradedSegmentSpecial,segmentSpecialClass_of_object E T _ A hi hA,finiteLengthClass,
    ofRepresentation_eq_of_equiv hg hi e]

theorem specialDerivative_of_not_dvd (k : ℕ) (hk : 0 < k) (hl : k < Δ.degree)
    (hn : ¬ Δ.rank ∣ k) : letI := T.topology
    D k c = 0 := by
  let := T.topology
  have hJ := (segmentHeadJacquetFormula.{v,max v w} E T Δ π
    (segmentSpecialObject_spec E T Δ)).1 k hk hl hn
  have hs := subsingleton_derivative_of_jacquet T ψ (Nat.sub_pos_of_lt hl) hk
    (Nat.sub_add_cancel hl.le) hl.le π hJ
  rw [derivativeComponent_of_le E T ψ hl.le,segmentSpecialClass,finiteLengthClass,
    derivativeK0_ofRepresentation,
    SmoothRep.IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton,map_zero]

theorem specialDerivative_top : letI := T.topology
    D Δ.degree c = gradedUnit E T := by
  let := T.topology
  rw [derivativeComponent_of_le E T ψ le_rfl,segmentSpecialClass,finiteLengthClass,
    derivativeK0_ofRepresentation]
  apply gradedInclusion_eq_gradedUnit E T (Nat.sub_self _)
  exact (segmentHeadTopDerivativeLineEquiv T ψ Δ π (segmentSpecialObject_spec E T Δ)).finrank_eq.trans
    (Module.finrank_self ℂ)

theorem specialDerivative_multiple (q : ℕ) : letI := T.topology
    D (q * Δ.rank) c = specialTailClass E T Δ q := by
  let := T.topology
  rw [specialTailClass]
  split_ifs with h he
  · by_cases hz : q = 0
    · subst q
      have ht : Δ.terminal 0 h = Δ := by
        have hb := Δ.member_zero
        unfold Segment.terminal
        rw [hb]
        rfl
      rw [ht,zero_mul,derivativeComponent_of_le E T ψ (Nat.zero_le _),derivativeK0_zero]
      rfl
    · exact specialDerivative_cut E T ψ Δ q (Nat.pos_of_ne_zero hz) h
  · subst q
    exact specialDerivative_top E T ψ Δ
  · have hlt : Δ.degree < q * Δ.rank := Nat.mul_lt_mul_of_pos_right (by omega : Δ.length < q) Δ.rank_pos
    rw [derivativeComponent_of_lt E T ψ hlt, LinearMap.zero_apply]

/-- The total derivative is the sum of the terminal segments, including the
unchanged special quotient and the empty tail. -/
theorem gradedDerivative_special : letI := T.topology
    gradedDerivative E T ψ (gradedSegmentSpecial E T Δ) =
      ∑ q ∈ Finset.range (Δ.length + 1), specialTailClass E T Δ q := by
  let := T.topology
  rw [gradedSegmentSpecial, gradedDerivative_homogeneous]
  let f := fun q => q * Δ.rank
  have hf : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_right Δ.rank_pos h
  have hs : (Finset.range (Δ.length + 1)).image f ⊆ Finset.range (Δ.degree + 1) := by
    intro k hk
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_right Δ.rank (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))))
  have hz : ∀ k ∈ Finset.range (Δ.degree + 1), k ∉ (Finset.range (Δ.length + 1)).image f →
      D k c = 0 := by
    intro k hk hn
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hd : ¬ Δ.rank ∣ k := by
      rintro ⟨q,rfl⟩
      apply hn
      refine Finset.mem_image.mpr ⟨q,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), Nat.mul_comm _ _⟩
      exact le_of_not_gt (fun h => (not_lt_of_ge hk')
        ((Nat.mul_lt_mul_of_pos_right h Δ.rank_pos).trans_eq (Nat.mul_comm _ _)))
    have hk0 : k ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
    have hne : k ≠ Δ.degree := by rintro rfl; exact hd ⟨Δ.length, Nat.mul_comm _ _⟩
    exact specialDerivative_of_not_dvd E T ψ Δ k (by omega) (by omega) hd
  rw [← Finset.sum_subset hs hz, Finset.sum_image hf.injOn]
  exact Finset.sum_congr rfl fun q _ => specialDerivative_multiple E T ψ Δ q

end Langlands.Endoscopy.ECR.SymmetricBlocks
