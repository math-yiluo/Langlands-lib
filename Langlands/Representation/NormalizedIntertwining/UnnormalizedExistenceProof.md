# Existence of rational presentations of the unnormalized intertwining operators

`Langlands.NormalizedIntertwining.unnormalizedPresentationExistence_proof`
proves `Langlands.NormalizedIntertwining.UnnormalizedPresentationExistence`.
It applies the two constructions by ambient rank to the underlying Haar
measure of the supplied self-dual measure. The positive-rank construction
works for any additive Haar measure on the field. The rank-zero
construction uses the mass-one empty product.

In positive rank, the proof compares the given inversion-coordinate measure
with a compatible measure on the quotient of the two radicals. The tensor
product at exponent zero is admissible and of finite length. A uniform
power of the matrix norm bounds its scalar coefficients, and a spherical
majorant on lower unipotent representatives absorbs this growth on an
open decay region. The Gindikin–Karpelevich root condition gives integrability
of the majorant. The root calculation places an entire cone of block
parameters in the region. See [the measure comparison](UnnormalizedQuotientMeasure.md),
[the convergence proof](UnnormalizedConvergence.md), and
[the cone calculation](UnnormalizedRegion.md).

Opposite Iwahori contractions give a uniform clearing factor for the
compact operators. Local domination and Laurent divisibility give a
regular denominator nonvanishing throughout the decay region.
Continuation gives a polynomial numerator on the fixed compact pictures,
realized by actual intertwining maps at every character. The block
determinants pull this family back to the block parameters. A linear
retraction onto the source compact picture extends the chart numerator
to all functions on \(K\), and Weyl left translation and tensor reindexing
give the target restriction. On the cone the denominator cancels,
and the transported value satisfies the weak standard integral with
the prescribed measure. See [rationality](UnnormalizedRationality.md),
[continuation](UnnormalizedContinuation.md), and
[the presentation construction](UnnormalizedPositiveRank.md).

## Sources

- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
  d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), §IV.1,
  Théorème IV.1.1, pp. 276–278. The convergence cone and compact-picture
  rationality here specialize that theorem to the block parabolics of
  \(\mathrm{GL}_N\).
- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
  Ann. Sci. ÉNS (4) 22 (1989), §I.1, p. 607. The unnormalized operator is
  their \(M(\sigma,\pi,s)\), with the conventions spelled out in
  [the statement](UnnormalizedExistence.md).
