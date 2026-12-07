import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Group.GL.SingletonBlocks
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscretePairReduction
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions

/-!
# Denominators of singleton permutations

The denominator obtained by composing adjacent transpositions along a reduced
expression is the product of the rank-one regularizers over the inversions.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open BlockShape

variable {F : Type} [RCLike F] [MeasurableSpace F] {n : ℕ}

/-- On singleton inducing data, length-additive composition preserves the
product of the two presentation denominators. -/
def SingletonPresentationComposition (μ : AdditiveHaarMeasure F) (n : ℕ) {D : Type*}
    (HasData : Block F 1 → D → Prop) : Prop :=
  ∀ (π : Blocks F (singletons n)) (d : Fin n → D), (∀ a, HasData (π a) (d a)) →
    ∀ (u v : Equiv.Perm (Fin n)),
      permutationInversionCount n (u * v) =
        permutationInversionCount n u + permutationInversionCount n v →
      ∀ (P : MeromorphicFamily π (permutedBlocks v π) id (permutedParameter v))
        (Q : MeromorphicFamily (permutedBlocks v π)
          (permutedBlocks u (permutedBlocks v π)) id (permutedParameter u)),
        IsUnnormalizedPresentation μ v π P → IsUnnormalizedPresentation μ u (permutedBlocks v π) Q →
        ∃ R : MeromorphicFamily π (permutedBlocks (u * v) π) id (permutedParameter (u * v)),
          IsUnnormalizedPresentation μ (u * v) π R ∧
          ∀ s, R.den s = Q.den (permutedParameter v s) * P.den s

/-- Adjacent swap presentations with specified denominators and a
denominator-preserving composition law give a presentation with the
product denominator for any singleton permutation. -/
theorem singletonPresentation_of_adjacent (μ : AdditiveHaarMeasure F) {D : Type*}
    (HasData : Block F 1 → D → Prop) (regularizer : D → D → ℂ → ℂ)
    (hadjacent : ∀ (π : Blocks F (singletons n)) (d : Fin n → D),
      (∀ a, HasData (π a) (d a)) → ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
      ∃ P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
          (permutedParameter (Equiv.swap i j)),
        IsUnnormalizedPresentation μ (Equiv.swap i j) π P ∧
        ∀ s, P.den s = regularizer (d i) (d j) (s i - s j))
    (hcompose : SingletonPresentationComposition μ n HasData)
    (π : Blocks F (singletons n)) (d : Fin n → D) (hπ : ∀ a, HasData (π a) (d a))
    (w : Equiv.Perm (Fin n)) :
    ∃ P : MeromorphicFamily π (permutedBlocks w π) id (permutedParameter w),
      IsUnnormalizedPresentation μ w π P ∧
      ∀ s, P.den s = ∏ p ∈ permutationInversions n w,
        regularizer (d p.1) (d p.2) (s p.1 - s p.2) := by
  classical
  generalize hk : permutationInversionCount n w = m
  induction m using Nat.strong_induction_on generalizing π d w with
  | h m ih =>
    by_cases hw : w = 1
    · subst w
      obtain ⟨P, hP, hden⟩ := exists_identity_unnormalized μ π
      exact ⟨P, hP, fun s => by rw [hden, permutationInversions_one, Finset.prod_empty]⟩
    obtain ⟨i, j, hij, hd⟩ := Langlands.GeneralLinear.PositiveSpherical.exists_adjacent_descent hw
    let v := Equiv.swap i j
    let u := w * v
    have huv : u * v = w := by simp [u, v, mul_assoc]
    have hdec : permutationInversionCount n u + 1 = permutationInversionCount n w :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hlen : permutationInversionCount n (u * v) =
        permutationInversionCount n u + permutationInversionCount n v := by
      rw [huv, show permutationInversionCount n v = 1 from
        permutationInversionCount_simpleReflection hij.symm, hdec]
    have hlt : permutationInversionCount n u < m := by omega
    obtain ⟨P, hP, hPden⟩ := hadjacent π d hπ i j hij
    obtain ⟨Q, hQ, hQden⟩ := ih _ hlt (permutedBlocks v π) (fun a => d (v⁻¹ a))
      (fun a => hπ (v⁻¹ a)) u rfl
    obtain ⟨R, hR, hRden⟩ := hcompose π d hπ u v hlen P Q hP hQ
    rw [← huv]
    refine ⟨R, hR, fun s => ?_⟩
    rw [prod_permutationInversions_mul_of_length_additive u v hlen,
      show permutationInversions n v = {(i, j)} from permutationInversions_swap_adjacent hij,
      Finset.prod_singleton, mul_comm]
    exact (hRden s).trans (congrArg₂ (· * ·)
      (hQden (permutedParameter v s)) (hPden s))

end Langlands.NormalizedIntertwining.Archimedean
