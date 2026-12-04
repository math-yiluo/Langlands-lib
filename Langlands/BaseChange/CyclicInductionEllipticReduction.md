# Reduction of cyclic induction matching to regular elliptic elements

The module reduces `CyclicInductionFundamentalLemmaStatement` to its
regular elliptic case.

## Definitions and statements

`sphericalMatchingAtInducingRank F E rH P` collects, for one inducing
rank `rH + 1`, all hypotheses of the fundamental lemma:

- an `F`-automorphism `σ` of `E` with `IsCyclicAlgebra σ d`;
- ambient rank `rG + 1 = (rH + 1) d`;
- equal absolute ramification indices, so `E/F` is unramified;
- the tame bound `rG + 1 < p`;
- a character `κ` of `F^×` with the norm subgroup as kernel;
- an `F`-basis `bas` of `E` that is an `O_F`-basis of `O_E`, stated
  through normalized absolute values;
- a unit `e` with `σ e = (-1)^{(rH+1)(d-1)} e`;
- a Hecke map `B` with `IsUnramifiedInductionHeckeHom`.

It asserts `KappaMatchAtRank` for every spherical `φ` on `GL_{rG+1}(F)`
and its image `B φ` at every inducing element `γ ∈ GL_{rH+1}(E)` that
satisfies `P d bas γ`. The identity uses the spherical Haar measures,
which give the maximal compact subgroups mass one.

`CyclicInductionRegularEllipticStatement` asserts this, for `p`-adic
fields `F` and `E` in independent universes and every `rH`, with `P`
requiring that the restriction of `γ` to `F` is regular elliptic.

`CyclicInductionEllipticReductionStatement` is the implication from
`CyclicInductionRegularEllipticStatement` to
`CyclicInductionFundamentalLemmaStatement`. The theorem
`cyclicInductionEllipticReduction` proves it.

## Proof

The proof first shows `sphericalMatchingAtInducingRank` with `P`
requiring that the restriction of `γ` be regular semisimple. It proceeds
by strong induction on `rH`. Fix the data and such an element `γ`.

**Regularity.** At the identity power of `σ`,
`separable_charpoly_entrywiseAut_of_regular_restriction` shows that `γ`
itself is regular semisimple.

**Elliptic case.** If `γ` is regular elliptic, so is its restriction, by
`isRegularElliptic_restrictionEmbedding`. The elliptic hypothesis
applies.

**Nonelliptic case.**
`exists_twoBlock_of_regularSemisimple_of_not_regularElliptic` gives `x`
and a Levi element `L` of a proper two-block shape with
`x⁻¹ γ x = ι(L)`. The two blocks have sizes `mH i + 1`, with `mH i < rH`.
The corresponding ambient sizes `(mH i + 1) d` are smaller than
`rG + 1`, so they also satisfy the tame bound. The restriction of
`x⁻¹ γ x` is conjugate to that of `γ`, hence regular semisimple. By
`restrictionEmbedding_leviEmbedding` it is, after reindexing, the Levi
embedding of the restricted blocks, so each restricted block is regular
semisimple. `cyclicInductionEigenunit` supplies block eigenunits, and
`unramifiedInductionHeckeHom` supplies block induction Hecke maps. The
induction hypothesis then gives matching on both blocks, for all
spherical tests. `cyclicInductionTwoBlockAt` yields matching at
`x⁻¹ γ x`. `kappaMatchAtRank_iff` translates between the given-rank
form and `KappaMatchAt`, and `cyclicInductionMatchingConjugation`
transfers the identity from `x⁻¹ γ x` to `γ`.

**The target.** `AreKappaMatching` asks for `KappaMatchAt` at every
`γ` with regular semisimple restriction. The measures and test are
pushed forward and pulled back along the reindexing `finCongr hn`.
`kappaMatchAtRank_iff` identifies this with the given-rank statement
just proved.

## Source

This is the reduction in the proof of Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires : un lemme fondamental*,
Canad. J. Math. 43 (1991), Théorème VIII.5, pp. 894–895. There a
regular semisimple element of `H` is conjugated into a Levi in which it
is elliptic, and the theorem is deduced from the elliptic case,
Proposition VIII.4, by parabolic descent. The proof here descends one
two-block Levi at a time by induction on the rank. The normalizations
are those of Henniart–Herb, *Automorphic induction for GL(n) (over local
nonarchimedean fields)*, Duke Math. J. 78 (1995), 7.8, pp. 169–170.
