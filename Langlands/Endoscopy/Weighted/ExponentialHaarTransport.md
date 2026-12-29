# Comparing Haar transport in local exponential coordinates

The local prescription of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §2.8 p. 127, goes from a Haar measure on the quotient
torus to its Lie algebra, then through the inverse differential and
back to a measure on the connected fixed torus. This module separates
the measure argument from the identification of the exponential maps.

Let \(G,H\) be topological groups with Haar measures and \(X,Y\)
additive commutative groups with topologies. Use Borel measurable
spaces throughout. Let \(f:G\to H\) be a continuous homomorphism and \(a:Y\to X\) a
topological additive isomorphism in the opposite direction on the
coordinate spaces. For local subgroup charts \(e:X\to G\) and
\(d:Y\to H\), `SubgroupExp.Transport` requires
\[
   d(y)=f(e(a(y))),\qquad a_*dy=dx.
\]
The chart domains correspond under \(a\), the source chart has compact
image, and both charts preserve the specified volumes on open subsets
of their domains.

`Transport.compatible` shows that these conditions imply `MatchesHaar`
for Haar measures. Injectivity of the second chart gives injectivity
of \(f\) on the first chart image. That compact open subgroup maps
onto the other open image. Applying the two volume equations to the
full domains proves equality of their masses.

For the converse `exists_transport` assumes that \(X,Y\) are topological
additive groups, \(X,G,H\) are locally compact Hausdorff, and \(X,G\)
are second countable. The isomorphism \(a\) gives the same topological
properties on \(Y\) as on \(X\). Second countability of \(X\) is used
in the open mapping argument for the local Haar scale of the source
chart. Under these hypotheses start with matching Haar measures and
a source chart. Intersect its image with the compact open subgroup
witnessing the match. The restricted image is an open subgroup, hence
closed in the compact subgroup. The open mapping theorem applies to
the homomorphism onto its open range. Composing the restricted chart
with \(f\) and changing coordinates by \(a\) gives the target chart.
The source Lie measure comes from the local Haar scale of the first
chart. Its image under \(a^{-1}\) gives the target Lie measure, since
local Haar transport preserves the volumes of all subsets of the
chosen compact open subgroup.
