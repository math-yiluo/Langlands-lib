# Testing elliptic coefficient identities

In James Arthur, *A stable trace formula I. General expansions*, §7,
Lemma 7.2 on pp. 95–97, the comparison of elliptic coefficients is
equivalent to equality of two forms. For quasi-split groups, vanishing
of the coefficients off the stable basis is equivalent to stability
of the residual form. `EllipticCriteria` states these equivalences
separately, using the elliptic indices and the admissible tests of
§§1–2. In particular, the second equivalence concerns all admissible
indices in the extended elliptic set outside its stable subset.

`EllipticDetectionStatement` gives sufficient hypotheses for this
step of the proof. It uses the ordinary variation of tests, the stable
basis condition and constancy of Weyl tuples on the semisimple parts.
The elliptic input support and local finiteness hypotheses are those of
`GeometricExpansionStatement`. The smaller groups supply the stable
coefficients in `C.lower`, with the dimension and inner form conditions
of `AuxiliaryTransfer`. No comparison of coefficients on the group
under consideration enters the hypotheses.

For admissible replacement one only needs the parts in
`activeEllipticParts`. A part belongs to this set when its locus is
admissible and either an invariant input or a lower coefficient mapping
to the part is nonzero. Thus no test needs to realize a germ on a
part excluded by admissibility.

The second assertion specializes this criterion to the Hecke space
when $S$ contains a finite place. It assumes the stated local
normalization, basis, multiplier, Weyl regularity and unipotent
localization inputs. The arithmetic input `EllipticImagePolynomials`
requires a diagonal Weyl tuple in the image locus of each relevant
admissible lower elliptic index with admissible target. It requires
neither a rational point of the group in that locus nor admissibility
of every image. The corresponding rationality for the invariant input
comes from the definition of the global elliptic orbits. For a purely
archimedean $S$ the first assertion retains the replacement hypothesis.
