# Picard dimension for the regular centralizer on a geometric disc

This is the specialization of `CameralPicardStatement` to the local
Picard group in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§3.7–3.8, printed pp. 47–49. A pinning over a field \(k\) determines
the root datum. A disc over an algebraically closed extension \(K/k\)
carries a characteristic parameter \(a\), regular on its puncture.

`discGroup` bundles the pullback of the regular centralizer as a
commutative group scheme, assuming commutativity. Its underlying group
scheme is definitionally `localCentralizer`. Assuming also smoothness,
`DiscPicardResult` asks for a comparison with the fixed Weil group of
the cameral cover of `discArc p a`, invertible on the puncture and
satisfying `FixedWeil.TangentComparison`, together with
`CameralPicardResult` for this same comparison.

`discPicard_of_comparison` deduces the result from
`CameralPicardStatement` and `HasDiscComparison` in good characteristic.
The two lattices are finite free by splitting the pinned torus.
Good characteristic persists over \(K\), and regularity on the puncture
gives the required nonvanishing of the discriminant.
`discPicard_of_root` supplies the comparison from an identification
with the cameral root functor over \(k\). In `discPicard_of_factorization`,
the regular centralizer comparison gives smoothness and commutativity,
and the cameral comparison and factorization give the requisite map
by the results of `DiscComparison`. These comparison statements and
`CameralPicardStatement` are explicit inputs.

`DiscPicardResult.finite` recovers finiteness of the cameral algebra.
`DiscPicardResult.dimension` uses the defining equality of the underlying
functor of `localPicard` with the affine Grassmannian of
`localCentralizer`. It gives a presentation with finite type stages
and identifies the dimension of every presentation with
\(\delta\), the dimension of the Weyl invariants of the Lie tensor
normalization quotient. A geometric cameral lift exists, and every such
lift has free orbit and satisfies \(2\delta+c=d\), where \(c\) is the
conductor of its inertia action and \(d\) is the discriminant order.
