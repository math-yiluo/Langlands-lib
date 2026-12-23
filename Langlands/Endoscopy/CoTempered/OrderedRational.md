# Rational orbital sums for residual slices

`Langlands.Endoscopy.CoTempered.OrderedRationalStatement` is an internal
comparison for the paired Levi normalization in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, §1.10, pp. 30–31. It uses the rational
quotient comparison `OrderedOrbitalStatement` and a `ProductChart` on the
same ordered cuts as `OrderedProduct.Matches`.

Fix the GL blocks and a homeomorphism `e` to the packet tuple space.
At each GL point take the residual slice of the source test after `e`,
and of the target test after the inverse target chart. The target has
identity-component support on both residual factors. The source is
unrestricted. `OrderedProduct.Slices` asks that these functions have
rational representatives identifying the weighted integrands on the
quotients in the chart. It compares the target in the table coordinates
specified by `OrderedResidual.toKeys`.

The first conclusion asserts that such families of representatives
exist. The individual representatives are chosen pointwise. For every
such choice and each rational regular row, `OrderedProduct.RawTests`
realizes the transfer sum with `Transfer.rawFactor` and the stable
orbital integral as Schwartz–Bruhat functions on the two GL products.
In particular these functions are locally constant and compactly
supported even though no regularity is required of the choices.

The final equivalence tests `OrderedProduct.Matches` by comparing the
cycle product sums on those raw test functions for all rational rows
and all tuples of cycle indices. `LeviIndex.ratio` still multiplies the
source sum. The common nonzero scale of the rational chart cancels.
The comparison supplies neither the rational chart itself nor a
spectral identity for the original extension.
