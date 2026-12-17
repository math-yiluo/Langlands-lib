import Langlands.Endoscopy.TwistedGL.ReorderingValue
import Langlands.Representation.NormalizedIntertwining.NormalizedRangeChain
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof

/-! # Nonvanishing of normalized operators from a sorted list of GL blocks -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining

universe uF uV

set_option maxHeartbeats 1200000 in
/-- Starting in the closed chamber, a normalized value exists and remains nonzero
under target identification and any further regular normalized operator. -/
private theorem sortedValue_nonzero
    {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (B : BlockShape N) (ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (t : Fin B.length → ℂ) (r : Equiv.Perm (Fin B.length))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (ρ i).representation)
    (ht : Antitone (fun i => (t i).re))
    {D : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData D}
    {s : Fin D.length → ℂ} (hD : permutedShape B r = D)
    (hπ : HEq (permutedBlocks r ρ) π) (hs : HEq (permutedParameter r t) s) :
    ∃ U, IsNormalizedValue F ψ ν r ρ t U ∧
      letI := F.canonicalTopologicalData.topology
      let A := (inducedCast F.canonicalTopologicalData hD hπ hs).toIntertwiningMap.comp U
      A ≠ 0 ∧ ∀ (w : Equiv.Perm (Fin D.length)) R,
        IsNormalizedValue F ψ ν w π s R → R.comp A ≠ 0 := by
  subst D
  have hπ' := eq_of_heq hπ
  have hs' := eq_of_heq hs
  subst π s
  have regular (σ : Equiv.Perm (Fin B.length)) :=
    temperedHolomorphy.{uF, uV} p F ψ ν N B ρ hρ σ t (by
      intro ij hij
      rw [Complex.sub_re, sub_nonneg]
      exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le)
  obtain ⟨U, hU⟩ := (regular r).1.exists_value
  refine ⟨U, hU, (regular r).2 U hU, ?_⟩
  intro w R hR
  let w' : Equiv.Perm (Fin B.length) := w
  obtain ⟨V, hV⟩ := (regular (w' * r)).1.exists_value
  have hcomp := normalizedValue_comp.{uF, uV} normalizedCocycle
    (σ' := w') (fun i => ⟨(hρ i).1, (hρ i).2.1⟩) hU hR hV
  exact fun hz => (regular (w' * r)).2 V hV (hcomp.trans hz)

set_option maxHeartbeats 1200000 in
/-- The operator assertion underlying AGIKMS Lemma 3.3.1, before taking the image
of the second operator. -/
theorem reorderingNonzero : ReorderingNonzeroStatement.{uF, uV} := by
  intro p _ F ψ ν N D π s r hπ hs
  obtain ⟨U, hU, hne⟩ := sortedValue_nonzero.{uF, uV} F ψ ν (permutedShape D r⁻¹)
    (permutedBlocks r⁻¹ π) (permutedParameter (B := D) r⁻¹ s) r
    (fun i => hπ ((r⁻¹)⁻¹ i)) (by
      intro i j hij
      change (s ((r⁻¹)⁻¹ j)).re ≤ (s ((r⁻¹)⁻¹ i)).re
      rw [inv_inv]
      exact hs hij)
    (permutedShape_undoSort D r) (permutedBlocks_undoSort_heq F.canonicalTopologicalData D r π)
    (heq_of_eq (permutedParameter_undoSort D r s))
  have unique : ∀ A, IsReorderingValue F D π s r ψ ν A → A = reorderingMap F D π s r U := by
    rintro A ⟨V, hV, rfl⟩
    rw [hV.unique hU]
  refine ⟨⟨_, ⟨U, hU, rfl⟩, unique⟩, ?_⟩
  intro A hA
  rw [unique A hA]
  exact hne

end Langlands.Endoscopy.TwistedGL
