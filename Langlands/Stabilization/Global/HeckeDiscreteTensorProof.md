# Product bases on the ordinary discrete expansion

`heckeDiscreteTensor` proves [HeckeDiscreteTensorStatement](HeckeDiscreteTensor.md).
It first constructs a tensor model from `LocalProducts C` and
`SphericalSupport`. For the ordinary discrete expansion it then deduces
`SphericalSupport` from `VisibleLabels`. The local occurrence and measure
conditions in `LocalProducts C` remain hypotheses for the construction.

## Product bases in the prescribed coordinates

For each active label, `basisAt` first treats its local coordinates as
an arbitrary tuple equal place by place to the localization of its global
datum. Substitution of this equality removes the casts in both the
insertion and the projection. The product of the point identifications
is a topological group isomorphism by continuity in each coordinate in
both directions. The global and local expansions supply irreducibility.
Together with unitarity, the outside spherical character and the local
occurrence map, this lets `HeckeSphericalTensorStatement` give a normalized
pure tensor realization spanning a dense subspace of the fixed vectors.

`HeckePureTensorsStatement` uses the calibration at the datum $e$ of
the label to give a product basis $B$ whose positive Haar scalar $c_B$
satisfies

$$
\left(\prod_{v\in S} \mathrm{scale}_{C(e)}(v)\right)c_B = 1
\quad\text{in } \mathbb C.
$$

Both criteria use `HeckeOutsideHaarStatement`. In `tensorOfProducts`,
choosing these bases for all active labels leaves the coordinates
unchanged, so the resulting `TensorModel` $R$ has `R.C = C`. For an
inactive index whose datum belongs to `T.U`, a nonzero outside fixed
vector would contradict `SphericalSupport.support`.

## Visibility on a realized copy

For `J.expansion t c M`, apply `HeckeSphericalCopyStatement` using
`VisibleLabels.cover` and the realization supplied by `M` for each
index. This gives unitarity. For indices with datum in `T.U`, the
displayed set contains the infinite places and the required bad places,
and the levels agree off this set. Every active index has datum in `T.U`
by `T.unramified`. The visibility rule then gives a visible isotypic
part, hence a joint label and its spherical equation on the realization.
Conversely, for any index with datum in `T.U`, a nonzero outside fixed
vector implies visibility and therefore activity.

On simple data the central subgroup is trivial, so the
outside Haar statement gives the central unit condition. The hypothesis
on the remaining data supplies it everywhere else in the finite set.
