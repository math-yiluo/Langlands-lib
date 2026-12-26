# Neutral norm and differences under a bound on inertia

The theorem `Langlands.Ngo.Hitchin.tameInertiaNorm` proves
`TameInertiaNormStatement`. A finite group \(G\) acts over a base \(X\) on a
finite flat cover \(Z\), and every element fixing a geometric point of \(Z\)
has order dividing \(n\), a unit in the ground field. The statement concerns
the action on a power \(K\) of the restriction of units that combines the deck
transformations with an integral representation of \(G\). The proof follows
the infinitesimal lifting method of `SmoothNorm`. In place of the invertibility
of the order of \(G\), it uses an element of trace one on the pulled-back
cover.

## Coordinates on an affine test

On an affine test \(T\), `PowerCoordinates.pointsEquiv` and
`UnitRestriction.points` identify the points of \(K\) over \(T\) with tuples
of units of the ring \(B\) of global functions on \(T\times_X Z\)
(`TameInertia.tuple`). `reduced_tuple` checks the reduction condition
coordinate by coordinate, using naturality of the representation of units.
`tuple_action` computes the combined action of \(g\). Each unit is first
pulled back along the inverse deck transformation. Then products of powers
are taken according to the matrix of \(\rho(g)\) in the given integral
basis.

## Averaging on square-zero kernels

Let \(T=\operatorname{Spec}D\) be an affine test with a square-zero ideal
\(I\subseteq D\). By `square_on_cover` of `TameInertiaTraceOnCover`, the
kernel of restriction from \(B\) to the cover of
\(\operatorname{Spec}(D/I)\) is square-zero. `trace_on_cover` produces
\(w\in B\) with \(\sum_g g(w)=1\). It transfers the hypothesis on geometric
stabilizers from \(Z\) to \(\operatorname{Spec}B\) and applies `trace_one`
of `TameInertiaTraceOne`. The weights of `unitAveraging` in
`TameInertiaUnitWeights` multiply the infinitesimal part of each coordinate
by \(g(w)\). Thus `induced_averaging` gives an `Averaging` structure on
every reduction kernel, that is, `HasAveraging` for the induced action. It
also uses the group action laws on \(K\), compatibility of the action with
restriction of points and `stable_on_cover`.

## Conclusion

The averaging lemmas of `TameInertiaAverage` correct infinitesimal lifts.
`TameInertiaAverageSmooth` turns these corrections into smoothness of the
fixed group, of the norm and of the differences map.
`TameInertia.induced_fixed_smooth` records smoothness of the full fixed
group, including its nonidentity components. The neutral norm and
differences presentations follow from `TameInertia.neutralNorm`, which uses
affineness, smoothness and geometrically connected fibres of \(K\) supplied
by `PowerCoordinates.affine`, `PowerCoordinates.smooth` and
`PowerCoordinates.connected`. The unit hypothesis on \(n\) in \(k\) is
transported to the global functions on \(X\) along its structure morphism.
