# Stable support in the two Levi enumerations

In J. Arthur, *A stable trace formula I. General expansions*, §10,
pp. 139–140, the same stable Levi coefficients occur on both sides of
the rearrangement. This module uses their recursion from §7, (7.3)–(7.4),
to transport membership in the finite supports of `UnipotentProducts`
and `UnipotentFlags`.

`FlagIndex` takes residual source indices of the proper auxiliary groups
and, for a quasi-split group, also those of the group itself. These are
indices before taking support. `Sources.realizeFlag` uses nonvanishing
of the stable coefficient to construct a distinguished occurrence at
the indicated level. Equality of two realizations first identifies the
overgroup and then the source index by injectivity of product realization.
The source label, Weyl orders and overgroup weight are preserved.

`OrbitSources` starts with embeddings into the source indices, pointwise
order and weight identities and changes of stable labels in one resolved
system. It requires nonvanishing only for the marked product in each
class. Given `CoefficientRecursionStatement`, `Related.coeff_eq` identifies
all the other stable coefficients with that one, including the stable
coefficients of every extension. Thus the two embeddings give injections
`terms` and `lifts` into the finite sums. The weight identities pass
to these injections and `LeviOrbitFamily.counts` supplies both counts.
The partial inverse description of a fibre recovers the source indices,
so `related_product` and `related_flag` give the specified changes of
stable labels on every retained occurrence.

`orbitData` uses this construction in `IdentityAuxiliaries.OrbitData`.
For the comparison of bounded rows, the inverse fibre bijection supplies
the product coordinate to which the row comparison applies. The
construction assumes the geometric embeddings and label changes, the
added-place model and row comparisons, and common transfers on original
tests including vanishing conditions for omitted terms. It does not
deduce these inputs from endoscopy.
