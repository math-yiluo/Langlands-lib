# The geometric stalk comparison for canonical λ-adic realization data

`canonicalStalkComparison` proves `CanonicalStalkComparisonStatement` of
`Langlands.Geometry.LambdaAdicCoherentComparisonInputs` in universe `u`. Let `k`
be a finite field, `Ω` an algebraic closure of `k`, `𝒪` a complete discrete
valuation ring of characteristic zero with finite residue field of
characteristic `ℓ`, `K` its field of fractions, and `ℓ ≠ char k`. For every
coefficient presentation `P` and every λ-adic realization datum `D` over `Ω`
whose pullback isomorphisms are the canonical comparisons
(`D.HasCanonicalPullback`), the theorem gives a stalk comparison
`StalkComparison P D`. This is the comparison of the stalk of the λ-adic
realization at a geometric point with the extension of scalars of the limit of
the finite-level stalks, in the sense of SGA 4½, *Rapport*, §2, and of
Bhatt–Scholze, *The pro-étale topology for schemes*, §6.8.

## Proof

The statement fixes the instances `Fact (ringChar Ω).Prime` and
`Fact (ringChar Ω ≠ ℓ)` through `Algebra.ringChar_eq k Ω`; the proof introduces
the same two facts. Since `ℓ` is the characteristic of the residue field, the
image of `ℓ` in the residue field is zero, so `(ℓ : 𝒪)` lies in the maximal ideal
(`IsLocalRing.residue_eq_zero_iff` and `ringChar.Nat.cast_ringChar`).

The stalk comparison is `stalkComparisonOfIntegralLevel` of
`Langlands.Geometry.LambdaAdicCanonicalStalk`. That construction takes two
hypotheses besides `D` and `D.HasCanonicalPullback`: the membership of `(ℓ : 𝒪)`
in the maximal ideal, proved above, and the composition coherence
`Comparison.RespectsComposition (integralLevelComparison P)` of the finite-level
pullback comparisons. The proof supplies the latter by
`integralLevelComparison_respectsComposition` of
`Langlands.Geometry.LambdaAdicAmbientPullbackCoherence`.
