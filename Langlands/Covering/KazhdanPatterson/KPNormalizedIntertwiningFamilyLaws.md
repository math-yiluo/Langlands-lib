# Uniqueness and the identity operator for normalized Kazhdan–Patterson intertwiners

Suppose the inducing character has a Hecke character for every positive root. On the flat family
through a section, any two normalized families for the same additive measure agree throughout
the strip \(n((\lambda_j+\operatorname{Re}\nu_j)-(\lambda_i+\operatorname{Re}\nu_i))<1\)
for \(i<j\). The identity permutation fixes these flat values.
`KPNormalizedFlatValueLaws` packages the two conclusions, and
`IsKPNormalizedIntertwiningFamily.flatValueLaws` proves them.

The normalization equation comes from the ratio of completed root \(L\)-factors in Kazhdan and
Patterson, *Metaplectic forms*, Proposition II.1.2 and p. 112. The comparison is a consequence of
the Library's definition of a normalized family. Choose the root Hecke characters and their
completed functions once for both sides. The regularity lemma for the factors gives a point in the
open dominant chamber where the factors are analytic and the denominator is nonzero. These
conditions hold in a neighborhood of the point, where cancellation in the normalization equations
gives equality. At each group element the holomorphic identity theorem extends the equality across
the convex strip.

For the identity permutation the inversion set is empty and the integral equals evaluation of the
original flat family. That evaluation is entire in the parameter, so the same identity theorem
applies.
