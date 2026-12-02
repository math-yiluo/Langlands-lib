# The simultaneous source-normalized rank induction

The theorem `rationalSourceRankInduction` proves
`RationalSourceRankInductionStatement`. Assume the positive-rank
projected-level step `RationalSourceProjectedLevelRankStepStatement`. Then
for every bound `n` both
`RationalStrictlyLowerRankOrbitFinitenessStatement n` and
`RationalStrictlyLowerRankSourceFourierInjectivityStatement n` hold. This
is the induction on the relative rank of Waldspurger VIII.1 and VIII.5. Its
lower-rank input on the kernel side is the zero case of inversion used in
VIII.2.1.

## Finite projected levels at a source compact

The private lemma `finiteProjectedLevels_of_rankStep` takes a group of
positive relative rank, a generic cocharacter, a special vertex compact
`K` with its Iwasawa pair and a closed matrix representation `ρ`. It also
assumes orbit finiteness and source Fourier injectivity below
`relativeRootRank i`. It concludes `RationalCuspidalProjectedLevelsFiniteAt`
for `K` and `ρ`.

The step needs a representation that is integral on `K`.
`rationalCompactHeightAdaptation` gives a conjugate `ρ.conjugate g` that
is closed and whose height subgroup contains `K`. The step applies to that
conjugate. `rationalProjectedLevelHeightComparison` shows that the
projected level spans at the two closed heights are equal. This transfers
finite dimensionality back to `ρ`.

## Orbit finiteness at the exact rank

The private lemma `exactRankOrbitFiniteness_of_sourceProjectedLevels`
proves `RationalExactRankDiscreteSeriesOrbitFinitenessStatement n` for
`0 < n`, from both conclusions below `n`. Take a group of relative rank
`n` and choose the following data:

- a generic cocharacter `ν`, by `IsSplitTorus.exists_genericCocharacter`;
- the special packet compact `K` of `specialPacketCompact`, with its
  special vertex witness;
- the Iwasawa pair of the minimal standard parabolic with `K`, from the
  parabolic point products of `K` by
  `isIwasawaPair_of_pointProductEqualities`;
- a closed matrix representation of positive dimension, by
  `exists_isClosedSubgroup_fin_succ`.

The preceding lemma gives finite projected levels.
`rationalLocalOrbitFiniteness_of_finiteProjectedLevels`, the local VIII.5
implication, then gives discrete-series orbit finiteness for the group.

## Fourier injectivity at the next bound

The private lemma `sourceFourierInjectivity_succ_of_projectedLevels`
proves `RationalStrictlyLowerRankSourceFourierInjectivityStatement (n + 1)`
for `0 < n`, from both conclusions below `n`. For a group of rank below
`n` the hypothesis applies. Otherwise the group has rank `n`. Take the
maximal split torus, generic cocharacter, special vertex compact, closed
matrix representation, compact pictures, quotient Haars and displayed
inputs of the target. `relativeRootRank_eq_of_maximalSplitTori` shows that
the target's torus has rank `n`. The first lemma gives finite projected
levels at the target's compact and representation. Then
`sourceFourierInjectivity_of_finiteProjectedLevels` gives the target
`FourierInjectivityStatement` with these same compact, quotient Haars and
height.

## The induction

The proof is by induction on the bound `n`.

- At `0` orbit finiteness is `rationalStrictlyLowerRankOrbitFiniteness_zero`.
  Fourier injectivity is vacuous, since no rank is below `0`.
- At `1`, `rationalStrictlyLowerRankOrbitFiniteness_one_iff` reduces orbit
  finiteness to the rank-zero theorem
  `rationalRankZeroDiscreteSeriesOrbitFiniteness`. Fourier injectivity is
  `rationalStrictlyLowerRankSourceFourierInjectivity_one`.
- At `n + 2`, `rationalStrictlyLowerRankOrbitFiniteness_succ_iff` splits
  orbit finiteness into the bound `n + 1` and the exact rank `n + 1`. The
  latter and Fourier injectivity come from the two preceding lemmas at
  `n + 1`.

[Waldspurger (2003), VIII.1, VIII.2.1 and VIII.5, printed pp. 320–322 and 331–332](https://doi.org/10.1017/S1474748003000082)
