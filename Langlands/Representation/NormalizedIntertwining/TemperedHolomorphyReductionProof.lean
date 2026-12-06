import Langlands.Representation.NormalizedIntertwining.HolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions
import Langlands.Representation.Classification.TemperedUnitarityProof
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Reduction of the tempered holomorphy statement

Separate zero and positive gaps for an adjacent swap. To prove nonvanishing,
complete the given permutation to a stable sorting permutation and use the
cocycle to compare its regular value to the value in the strict range.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

private theorem sort_inv_lt {m : ℕ} (a : Fin m → ℝ) {i j : Fin m}
    (h : (Tuple.sort a)⁻¹ j < (Tuple.sort a)⁻¹ i) :
    a j < a i ∨ a j = a i ∧ j < i := by
  have hgraph := (Tuple.graphEquiv₂ a).strictMono h
  simp only [Tuple.graphEquiv₂_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hgraph
  exact Prod.Lex.toLex_lt_toLex.mp hgraph

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}

private theorem tempered_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    (hadj : AdjacentUnitaryHolomorphyStatement.{uF, uV})
    (hstrict : TemperedStrictHolomorphyStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  refine normalized_holomorphic_of_adjacent hcoc hunn hpair
    (fun {_} ρ => letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered ρ.representation)
    (0 ≤ ·) ?_ π hπ σ s hs
  intro n C ρ hρ i j hij t ht
  rcases eq_or_lt_of_le ht with heq | hlt
  · let _ := F.canonicalTopologicalData.topology
    refine hadj p F ψ ν n C ρ (fun k => ⟨(hρ k).1, (hρ k).2.1, ?_⟩) i j hij t heq.symm
    exact glTemperedUnitarity.{uF, max uF uV} p F F.canonicalTopologicalData
      (C.size k) (C.positive k) _ (ρ k).representation (hρ k).1 (hρ k).2.2
  · refine (hstrict p F ψ ν n C ρ hρ (Equiv.swap i j) t ?_).1
    intro ab hab
    rw [permutationInversions_swap_adjacent hij, Finset.mem_singleton] at hab
    subst ab
    exact hlt

set_option maxHeartbeats 3000000 in
/-- The adjacent unitary and strict tempered cases imply the tempered
holomorphy and nonvanishing statement. -/
theorem temperedHolomorphyReduction : TemperedHolomorphyReductionStatement.{uF, uV} := by
  intro hcoc hunn hpair hadj hstrict p _ F ψ ν N B π hπ σ s hs
  refine ⟨tempered_holomorphic hcoc hunn hpair hadj hstrict hπ σ s hs, ?_⟩
  intro A hA hzero
  obtain ⟨P, hP, hPs, rfl⟩ := hA
  let a (i : Fin B.length) := (s i).re
  let ρ := (Tuple.sort a)⁻¹
  let v := ρ * σ⁻¹
  have hv : v * σ = ρ := by simp [v, mul_assoc]
  let π' := permutedBlocks σ π
  let s' := permutedParameter σ s
  have hπ' (i : Fin (permutedShape B σ).length) := hπ (σ⁻¹ i)
  have hsv (ij) (hij : ij ∈ permutationInversions (permutedShape B σ).length v) :
      0 ≤ (s' ij.1 - s' ij.2).re := by
    have hinv := ((mem_permutationInversions_iff _ _ _).1 hij).2
    change ρ (σ⁻¹ ij.2) < ρ (σ⁻¹ ij.1) at hinv
    have hle := (sort_inv_lt a hinv).elim le_of_lt (fun he => le_of_eq he.1)
    exact sub_nonneg.mpr hle
  obtain ⟨Q, hQ, hQs⟩ := tempered_holomorphic (π := π') hcoc hunn hpair hadj hstrict hπ' v s' hsv
  have hirr (i : Fin B.length) : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible :=
    ⟨(hπ i).1, (hπ i).2.1⟩
  obtain ⟨R, hR, hRs, hcomp⟩ := exists_normalized_compose hcoc hunn hpair hirr hP hQ hPs hQs
  have hsstrict (ij) (hij : ij ∈ permutationInversions B.length (v * σ)) :
      0 < (s ij.1 - s ij.2).re := by
    rw [hv] at hij
    obtain ⟨hlt, hinv⟩ := (mem_permutationInversions_iff _ _ _).1 hij
    have h := (sort_inv_lt a hinv).resolve_right (fun he => (not_lt_of_ge hlt.le) he.2)
    exact sub_pos.mpr h
  have hnonzero := (hstrict p F ψ ν N B π hπ (v * σ) s hsstrict).2
    (R.value s) ⟨R, hR, hRs, rfl⟩
  apply hnonzero
  rw [hcomp, hzero, Representation.IntertwiningMap.comp_zero]
  rfl

end Langlands.NormalizedIntertwining
