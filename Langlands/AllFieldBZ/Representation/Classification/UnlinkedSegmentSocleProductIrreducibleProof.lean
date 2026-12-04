import Langlands.AllFieldBZ.Representation.Classification.UnlinkedSegmentSocleProductIrreducibleStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleDerivativeProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHighestDerivativeProof
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductSocleProof
import Langlands.AllFieldBZ.Representation.Classification.NonjuxtaposedSegmentSocleConstituentLevel
import Langlands.Representation.Classification.UnlinkedSegmentSocleProductIrreducibleProof

/-! Unlinked products are irreducible by the actual highest derivative. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData Langlands.GeneralLinear Langlands.AllFieldBZ.Derivative
open SegmentProductOrderedAssembly
open Langlands.Classification.UnlinkedSegmentSocleProductIrreducibleProof (subrepresentation_nontrivial)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private theorem truncations_unlinked
    (hfree : CuspidalIntegralTwistFreeness.{uF,uV} T)
    {n m : ℕ} (d : SegmentProductDatum.{uV,uF} T n) (e : SegmentProductDatum.{uV,uF} T m)
    (hlist : List.ofFn e.segments = (List.ofFn d.segments).filterMap SegmentContentShift.lower)
    (hu : ∀ i j, ¬ (d.segments i).IsLinked (d.segments j)) :
    ∀ i j, ¬ (e.segments i).IsLinked (e.segments j) := by
  intro i j hlink
  have hi : e.segments i ∈ List.ofFn e.segments := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hj : e.segments j ∈ List.ofFn e.segments := List.mem_ofFn.mpr ⟨j, rfl⟩
  rw [hlist, List.mem_filterMap] at hi hj
  obtain ⟨Δ, hΔ, hi⟩ := hi
  obtain ⟨Γ, hΓ, hj⟩ := hj
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hΔ
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hΓ
  rcases hlink.precedes_or_precedes with hpq | hqp
  · exact hu p q (precedes_of_lower_precedes hfree hi hj hpq).isLinked
  · exact hu q p (precedes_of_lower_precedes hfree hj hi hqp).isLinked

/-- The sufficient direction of Zelevinsky's Theorem 4.2 for actual segment socles. -/
theorem unlinkedSegmentSocleProductIrreducible (F : LocalFieldPackage.{uF})
    (T : F.TopologicalData) :
    UnlinkedSegmentSocleProductIrreducibleStatement.{uF,uV} F T := by
  let _ := T.topology
  let := T.valuativeRel
  let := T.localField
  obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter F.Carrier
  have hfree := cuspidalIntegralTwistFreeness.{uF,uV} T
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd hu
    cases n with
    | zero => exact Representation.isIrreducible_of_complex_finrank_eq_one _ (finrank_zeroDatum d)
    | succ N =>
      let k := ∑ i, (d.segments i).rank
      have hlen : 0 < d.length := by
        by_contra h
        have hz : d.length = 0 := by omega
        have hsum := d.degree_sum
        simp [hz] at hsum
      have hp : 0 < k :=
        Finset.sum_pos (fun i _ => (d.segments i).rank_pos) ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
      have hk : k ≤ N + 1 := by
        calc
          k ≤ ∑ i, (d.segments i).degree := Finset.sum_le_sum fun i _ =>
            Nat.le_mul_of_pos_left _ (d.segments i).length_pos
          _ = N + 1 := d.degree_sum
      obtain ⟨_, ⟨e, hlist, he, ⟨u⟩⟩, _⟩ := segmentSocleProductHighestDerivative.{uF,uV} F T ψ (N + 1) d hd k hk rfl
      have hIrr := ih (N + 1 - k) (by omega) e he (truncations_unlinked T hfree d e hlist hu)
      let J := generalLinearDerivative T ψ (N + 1) k hk
      let : (J.obj d.induced).IsIrreducible := SmoothRep.isIrreducible_of_iso u.symm hIrr
      have hsep : ∀ i j, (d.segments j).base ≠ (d.segments i).last.twist 1 :=
        fun i j h => hu i j (precedes_of_base_eq_last_twist hfree h).isLinked
      let : Nontrivial d.induced := segmentSocleProduct_nontrivial T d hd
      refine { toNontrivial := subrepresentation_nontrivial _, eq_bot_or_eq_top := fun S => ?_ }
      by_contra hS
      push Not at hS
      have hlt₁ := nonjuxtaposedSegmentSocleDerivativeStrictMono T segmentSocleDerivative ψ N d hd hsep
        k ⟨hp, hk⟩ rfl (bot_lt_iff_ne_bot.mpr hS.1)
      have hlt₂ := nonjuxtaposedSegmentSocleDerivativeStrictMono T segmentSocleDerivative ψ N d hd hsep
        k ⟨hp, hk⟩ rfl (lt_top_iff_ne_top.mpr hS.2)
      have h₁ : (SmoothRep.hom (J.map (SmoothRep.subtype d.induced ⊥))).range <
          (SmoothRep.hom (J.map (SmoothRep.subtype d.induced S))).range := hlt₁
      have h₂ : (SmoothRep.hom (J.map (SmoothRep.subtype d.induced S))).range <
          (SmoothRep.hom (J.map (SmoothRep.subtype d.induced ⊤))).range := hlt₂
      rcases eq_bot_or_eq_top (SmoothRep.hom (J.map (SmoothRep.subtype d.induced S))).range with h | h
      · rw [h] at h₁
        exact not_lt_bot h₁
      · rw [h] at h₂
        exact not_top_lt h₂

end Langlands.AllFieldBZ.Classification
