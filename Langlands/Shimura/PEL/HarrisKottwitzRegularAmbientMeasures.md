# Ambient measures and geometric data for a split Harris test

`exists_normalizedSplitHaar` supplies Haar measures on the base local group,
the prime-to-\(p\) group and the unramified extension group. Each measure
gives its compact open level volume one. For a finite adelic level with the
specified split description, the base and prime-to-\(p\) measures together
with the supplied real measure form an `IsProductHaar` measure.

The proof takes `Measure.haarMeasure` of the three compact open subgroups
and uses `productHaarMeasure_eq_split` to identify the resulting ambient
product with the full level normalization.

`isMulRightInvariant_away_of_splitProductHaar` recovers right invariance
of the prime-to-\(p\) measure from `IsProductHaar`. The proof transports
right invariance back through the real–finite product and the finite
adelic splitting. At each step a compact neighborhood of the identity
in the first factor has positive finite measure, so right invariance
of the product implies right invariance of the second factor.

`isMulRightInvariant_extensionHaar` identifies the extension group with
the points of the scalar extension of the rational Harris similitude
group, using the evaluation topology. The scalar extension is connected
reductive, so its adjoint determinant character vanishes. The local
modular character theorem gives right invariance of Haar measure on
these points and hence on the extension group.

`geometricSide_splitLocalTest` supplies `GeometricSide` data for the real
packet average and the convolution of a finite adelic Hecke element with the
split extension of a local Hecke function. The proof identifies the split
test with its finite adelic Hecke element and evaluates the Hecke product
using `heckeConvolution_levelHecke`. It then applies
`kottwitzGeometricSide` to that product and to the averaged real test.

These are internal consequences of the split Haar and compact-quotient
constructions. They implement the ambient normalizations and test
functions used in Kottwitz, *On the \(\lambda\)-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
§§4–5.
