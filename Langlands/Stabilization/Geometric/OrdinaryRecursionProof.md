# Proof of the ordinary geometric recursion

The theorem `ordinaryRecursion` proves `OrdinaryRecursionStatement`.
It assembles the two expansions of Arthur, *A stable trace formula I.
General expansions*, §2, with the inductive construction and geometric
comparisons of §7.

## Invariant coordinates

For each setting and each range in use, `invariantExtraction` yields a
unique family of coordinates from the expansion of the given form. For
the elliptic range, `UsesRange` supplies the finite place and the Hecke
hypothesis is in `Inputs`. For an unused range the definition of
`Extracts` forces the zero family. Choose the resulting coordinates
pointwise. Two choices agree by the uniqueness at every setting and
range, hence by function extensionality.

The recovered coordinates have locally finite support on parts. Every
nonzero elliptic coefficient belongs to the admissible elliptic set by
the support condition of the recovered scalar series. At an unused
range both facts follow from the zero convention. These facts and the
assumed bound on preimages give `CoefficientSystem.Inputs`.

## Auxiliary terms and comparisons

For each realized transfer family, `realizedTransfers` gives matching
on all tests. Transport that proposition along the equality of the
setting together with its dependent family of transfers. This produces
matching for the very transfers in the coefficient system.
`coefficientInduction` gives strict decrease of rank and support at every
solution. Apply `heckeGeometricCriteria` with the given preservation of
global parts to obtain uniqueness, expansions and comparison criteria.
In the orbital case this step uses the specified invariant generation,
restriction and induction laws. In the elliptic case the comparison
uses local normalization, Hecke tests and the finite place.

By `localization` and Weyl constancy, admissibility of a basis index is
equivalent to admissibility of its part. On the extended elliptic set,
being outside the elliptic stable subset is equivalent to being outside
the stable basis, by the definition of that subset as an intersection.
These equivalences convert both elliptic criteria to the common form.
Finally the recovered block expansion equals the supplied linear form
on the test submodule. Substituting this identity in each direction
converts equality with the invariant block sum into equality with the
original form, with exactly the same test domain.
