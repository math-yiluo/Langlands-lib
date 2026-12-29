# Exponential normalization in a matching frame

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.8
p. 127, transports the measure from the endoscopic torus to the
connected twisted centralizer by passing through their Lie algebras.
This module identifies that local prescription with the group measure
in [DiagramOrbitMeasure](DiagramOrbitMeasure.md).

Work over a nonarchimedean local field of characteristic zero. For
the affine tori \(W,U\) in a [norm inverse](DiagramFixedIsogeny.md)
write \(f:W\to U\) for the inclusion of the connected fixed torus
followed by the quotient map. `DiagramNormInverse.inverseChart`
is \(j=(df)^{-1}\) as a continuous additive equivalence
\(\mathfrak u(F)\to\mathfrak w(F)\) for the module topologies.

`ExponentialHaar` asks for small open subgroup charts on both Lie
algebras whose graphs satisfy `IsLieExponential`. The domains
correspond under \(j\), the fixed chart has compact image, and the
exponentials commute with \(j\) and \(f\). The charts preserve the
volumes of open subsets of their domains and \(j\) sends the Lie
measure for \(U\) to the Lie measure for \(W\).

For Haar measures on the two groups of rational points,
`exponentialHaar_iff` proves that this is equivalent to local Haar
matching along \(f\). In one direction the chart image gives a compact
open subgroup on which to test the measures. Conversely a small
torus exponential on \(W\) exists without a prime bound. The rational
points are locally compact Hausdorff and second countable, as are the
finite dimensional Lie spaces. Thus the [subgroup chart construction](ExponentialHaarTransport.md)
applies to the Borel measures. The chart on \(U\) is a genuine
exponential by naturality under \(f\) and \(df\circ j=1\).

For `FrameCentralizers` the tame period supplied by the diagram
origin yields such a norm inverse. `exponential` proves that the
fixed torus Haar measure used for the orbit satisfies this prescription.
For every norm inverse of this frame `exponential_iff` proves uniqueness
among Haar measures by [local Haar transport](DiagramFrameHaar.md).
The closed embeddings identifying the connected centralizers remain
part of the frame data.
