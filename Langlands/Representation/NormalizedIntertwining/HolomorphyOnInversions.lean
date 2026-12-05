import Langlands.Representation.NormalizedIntertwining.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation
import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-!
# Holomorphy by induction on the inversion count

An adjacent descent gives a length-additive factorization. The inversion
conditions for the two factors follow from those for the original permutation.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

private theorem exists_adjacent_descent {m : ℕ} {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ 1) :
    ∃ i j : Fin m, j.val = i.val + 1 ∧ σ j < σ i := by
  cases m with
  | zero => exact (hσ (Subsingleton.elim _ _)).elim
  | succ m =>
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_descent hσ
    exact ⟨i, j, hij.symm, hd⟩

/-- The only inversion of an adjacent transposition is the pair it exchanges. -/
theorem permutationInversions_swap_adjacent {m : ℕ} {i j : Fin m} (hij : j.val = i.val + 1) :
    permutationInversions m (Equiv.swap i j) = {(i, j)} := by
  have hmem : (i, j) ∈ permutationInversions m (Equiv.swap i j) := by
    apply (mem_permutationInversions_iff m _ _).2
    have hlt : i < j := by omega
    exact ⟨hlt, by simpa only [Equiv.swap_apply_right, Equiv.swap_apply_left] using hlt⟩
  have hcard := permutationInversionCount_simpleReflection hij.symm
  rw [permutationInversionCount_eq_card_permutationInversions, Finset.card_eq_one] at hcard
  obtain ⟨a, ha⟩ := hcard
  have heq : (i, j) = a := Finset.mem_singleton.1 (ha ▸ hmem)
  exact ha.trans (congrArg (fun a => ({a} : Finset _)) heq.symm)

private theorem inversionCount_descent {m : ℕ} (σ : Equiv.Perm (Fin m)) {i j : Fin m}
    (hij : j.val = i.val + 1) (hd : σ j < σ i) :
    permutationInversionCount m (σ * Equiv.swap i j) < permutationInversionCount m σ := by
  have h := permutationInversionCount_mul_simpleReflection hij.symm hd
  exact h ▸ Nat.lt_succ_self _

private theorem mem_inversions_swap_of_descent {m : ℕ} (σ : Equiv.Perm (Fin m)) {i j : Fin m}
    (hij : j.val = i.val + 1) (hd : σ j < σ i) {ab : Fin m × Fin m}
    (hab : ab ∈ permutationInversions m (σ * Equiv.swap i j)) :
    (Equiv.swap i j ab.1, Equiv.swap i j ab.2) ∈ permutationInversions m σ := by
  let τ := Equiv.swap i j
  have he : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
  have hlen : permutationInversionCount m ((σ * τ) * τ) =
      permutationInversionCount m (σ * τ) + permutationInversionCount m τ := by
    rw [he]
    exact (permutationInversionCount_mul_simpleReflection hij.symm hd).symm.trans
      (congrArg (permutationInversionCount m (σ * τ) + ·)
        (permutationInversionCount_simpleReflection hij.symm).symm)
  rw [← he, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
  exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨ab, hab, by
    simp [permutationOnPairs, τ]
    rfl⟩)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

set_option maxHeartbeats 1500000 in
/-- Holomorphy on a condition on the real parts of inversion differences follows from
holomorphy for adjacent transpositions under the same condition. The class of blocks can
be specified by any pointwise predicate. -/
theorem normalized_holomorphic_of_adjacent
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    (Good : ∀ {n : ℕ}, (letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) → Prop)
    (C : ℝ → Prop)
    (hadj : ∀ {n : ℕ} {B : BlockShape n} (π : Blocks F.canonicalTopologicalData B),
      (∀ i, letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧ Good (π i)) →
      ∀ (i j : Fin B.length), j.val = i.val + 1 →
        ∀ s : Fin B.length → ℂ, C (s i - s j).re →
          IsNormalizedHolomorphicAt F ψ ν (Equiv.swap i j) π s)
    {N : ℕ} {B : BlockShape N} (π : Blocks F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧ Good (π i))
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, C (s ij.1 - s ij.2).re) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  suffices h : ∀ k (B' : BlockShape N) (π' : Blocks F.canonicalTopologicalData B'),
      (∀ i, letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (π' i).representation ∧ (π' i).IsAdmissible ∧ Good (π' i)) →
      ∀ (σ : Equiv.Perm (Fin B'.length)), permutationInversionCount B'.length σ = k →
        ∀ s : Fin B'.length → ℂ,
          (∀ ij ∈ permutationInversions B'.length σ, C (s ij.1 - s ij.2).re) →
          IsNormalizedHolomorphicAt F ψ ν σ π' s from
    h _ B π hπ σ rfl s hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B π hπ σ hk s hs
    have hirr (i : Fin B.length) : letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible :=
      ⟨(hπ i).1, (hπ i).2.1⟩
    by_cases hσ : σ = 1
    · obtain ⟨P, hP, hreg⟩ := exists_identity_presentation (ψ := ψ) (ν := ν) hunn hirr σ hσ
      exact ⟨P, hP, (hreg s).1⟩
    obtain ⟨i, j, hij, hd⟩ := exists_adjacent_descent hσ
    let τ := Equiv.swap i j
    have hlt : i < j := by omega
    have ht : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).2 ⟨hlt, hd⟩
    obtain ⟨P, hP, hPs⟩ := hadj π hπ i j hij s (hs (i, j) ht)
    have hdesc : permutationInversionCount B.length (σ * τ) < k :=
      hk ▸ inversionCount_descent σ hij hd
    have hs' (ab) (hab : ab ∈ permutationInversions B.length (σ * τ)) :
        C (permutedParameter τ s ab.1 - permutedParameter τ s ab.2).re := by
      have h := hs _ (mem_inversions_swap_of_descent σ hij hd hab)
      simpa only [permutedParameter, τ, Equiv.Perm.inv_def, Equiv.symm_swap] using h
    have ih' := ih _ hdesc (permutedShape B τ) (permutedBlocks τ π)
    obtain ⟨Q, hQ, hQs⟩ := ih' (fun a => hπ (τ⁻¹ a)) (σ * τ) rfl (permutedParameter τ s) hs'
    have hcomp := exists_normalized_compose hcoc hunn hpair hirr hP hQ hPs hQs
    obtain ⟨R, hR, hRs, _⟩ := hcomp
    have hreg : IsNormalizedHolomorphicAt F ψ ν ((σ * τ) * τ) π s := ⟨R, hR, hRs⟩
    have he : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    exact he ▸ hreg

end Langlands.NormalizedIntertwining
