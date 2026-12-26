# Proof of the inversion of the radical substitution in the orbit chart

`Langlands.Endoscopy.Weighted.Unramified.raoInverse` proves
[`RaoInverseStatement`](RaoInverse.md), the coordinate form of the inversion
of the radical substitution for the unipotent terms of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195.

The module applies the reduction `RaoInverse.raoInverse_of` of
[`RaoInverseReduction`](RaoInverseReduction.md) to three proved statements:

- `filteredInverse`, the [uniform polynomial inverse of a filtered
  displacement](FilteredInverseProof.md);
- `TorusCancellation.wallPolynomial`, the [finite family criterion in the wall
  algebra](WallPolynomialProof.md);
- `raoExponential`, the [exponential coordinates on positive weight
  spaces](RaoExponentialProof.md).

The construction of the inverse and the denominator calculation are described
on the page of the reduction.
