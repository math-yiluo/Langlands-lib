# Normalizations under a field extension

These lemmas give the geometric part of the comparison in
`FibrewiseDefectExtensionInvariantStatement`. Write \(p:X'\to X\) for
base change along a field extension \(K\to K'\). For
`IsCurveNormalization` the finite map \(\xi:Z\to X\) has normal source and
is an isomorphism over a dense open whose inverse image is also dense. In
particular one must keep track of density on both schemes. The target may
have nilpotents away from this open.

## Ascending a normalization

`normal_extension` applies `geometricallyNormal_tfae` from
`StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE`.
Over the algebraically closed field \(K\), every finite purely inseparable
extension is an isomorphism. Normality therefore passes the test for
geometric normality and persists after extension to \(K'\).

In `ascends`, paste the square for \(\xi\) to the square for \(X\) to
identify \(Z'\) with the field extension of \(Z\). Finiteness is stable
under base change. Both projections \(p\) and \(q:Z'\to Z\) are open,
so pulling back the two dense open sets preserves density. The result on
restricting a base-changed map from `NormalizedBaseChange` gives the
isomorphism over the pulled-back open.

## Descending existence

Suppose \(X'\) has a normalization. On a dense open \(V\subseteq X'\)
this map is an isomorphism, so \(V\) is normal. In `normal_open` the image
\(W=p(V)\) is open by openness of \(p\) and dense by continuity and
surjectivity. At every point of \(W\) choose a preimage in \(V\).
The map of local rings to that preimage is flat and local, hence faithfully
flat. `normal_stalk` descends the domain and integral closure properties
along this map. The stalk criterion now gives normality of \(W\).

For Noetherian \(X\) locally of finite type over a field,
`exists_normalization` takes `X.stacksNormalization`. The Nagata property
makes it finite. Its source is normal and it restricts to an isomorphism
over \(W\). Every generic point of the source maps to a generic point of
\(X\), hence lands in \(W\). This proves density of the inverse image.

## Comparing the actions

For a Noetherian target, `lift_action` applies
`IsCurveNormalization.existsUnique_lift` to the composite of \(\xi\) with
each automorphism of \(X\). Such composites preserve generic points.
Uniqueness proves the identity and product laws and identifies the lift
of the inverse as an inverse.

Given normalizations of both fibres, `comparison` uses the unique
isomorphism between the upstairs normalization and the base change of
the downstairs one to obtain a cartesian square with projection \(q\).
In `equivariant`, let \(a,a'\) be automorphisms commuting with \(p\),
with lifts \(b,b'\). The two composites \(q\circ b'\) and \(b\circ q\)
lift the same map \(a\circ p\circ\xi'\) to \(Z\). This map takes generic
points to generic points by birationality of \(\xi'\), flatness of \(p\)
and invertibility of \(a\). Uniqueness makes the two composites equal.
