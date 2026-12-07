import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscretePairReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RankOneBlockCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentationDenominator

/-!
# Reduction of the complex discrete pair to a singleton swap

The character case of the reduction in Mœglin–Waldspurger, Lemma I.4(ii):
both inducing blocks have size one and the only nonidentity permutation is
the adjacent transposition. Its regularizer is nonzero off the discrete lattice.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open BlockShape ComplexRankOneMoments ComplexRankOneChart

set_option backward.isDefEq.respectTransparency false

/-- A presentation of the adjacent complex singleton integral with its
rank-one regularizer implies the complex discrete-pair holomorphy assertion. -/
theorem complex_discretePair_of_singletonSwap
    (hswap : ∀ (a : ℂˣ) (π : Blocks ℂ (singletons 2))
      (d : Fin 2 → ComplexCharacterData) (i j : Fin 2),
      (∀ k (v : (π k).KFinite) g,
        v.val g = (complexSingletonChar d k g : ℂ) * v.val 1) →
      (∀ k, (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space) →
      (j : ℕ) = (i : ℕ) + 1 →
      ∃ P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
          (permutedParameter (Equiv.swap i j)),
        IsUnnormalizedPresentation (complexParameterSystem.selfDualMeasure a)
          (Equiv.swap i j) π P ∧
        ∀ s, P.den s = chartRegularizer (weightParity (d i) (d j))
          (s i - s j + (d i).exponent - (d j).exponent)) :
    DiscretePairHolomorphyFor ℂ complexParameterSystem := by
  intro a N B hB π t hπ σ s hs
  have hD (i : Fin B.length) := (hπ i).2
  choose d hp hd ht using hD
  have hsize (i : Fin B.length) : B.size i = 1 := (hp i).1.symm
  have hshape := eq_singletons_of_size_one hsize
  subst B
  change N = 2 at hB
  subst N
  obtain ⟨i, j, hij, rfl | rfl⟩ := pair_perm_eq_one_or_swap rfl σ
  · exact normalizedHolomorphicAt_one complexParameterSystem a π s (ds := fun k => [d k]) hp
  · have hχ (k : Fin 2) (v : (π k).KFinite) (g : Langlands.GeneralLinear 1 ℂ) :
        v.val g = (complexSingletonChar d k g : ℂ) * v.val 1 :=
      complexRankOneBlock_eval (hπ k).1 (hp k) v g
    have hχmem (k : Fin 2) : (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space := by
      let : Nontrivial (π k).KFinite := (hπ k).1.1.1
      exact (π k).character_mem_space_of_KFinite_eval (complexSingletonChar d k) (hχ k)
    obtain ⟨P, hP, hden⟩ := hswap a π d i j hχ hχmem hij
    refine complex_discretePair_of_unnormalized (fun k => (hπ k).2) hs
      ⟨P, hP, ?_⟩
    have hlt : i < j := by omega
    change P.den s ≠ 0
    rw [hden]
    apply chartRegularizer_weightParity_ne_zero
    intro l hl
    have hi : (d i).exponent.re = 0 := hd i
    have hj : (d j).exponent.re = 0 := hd j
    have hi' : (d i).weight / (2 : ℝ) = t i := ht i
    have hj' : (d j).weight / (2 : ℝ) = t j := ht j
    simp only [Complex.sub_re, Complex.add_re, hi, hj] at hl
    exact hs i j hlt l (by
      rw [Complex.sub_re]
      linarith)

/-- The complex case of the archimedean discrete-pair holomorphy assertion. -/
theorem complex_discretePairHolomorphy :
    DiscretePairHolomorphyFor ℂ complexParameterSystem :=
  complex_discretePair_of_singletonSwap fun a _π d _i _j hχ hχmem hij =>
    exists_complex_adjacentPresentation_with_denominator hij d hχ hχmem
      (complexParameterSystem.selfDualMeasure a)

end Langlands.NormalizedIntertwining.Archimedean
