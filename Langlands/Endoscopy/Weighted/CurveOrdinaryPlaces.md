# Ordinary places in the curve presentation

Let $X$ be a smooth curve over a finite field $k$, with formal coordinates
at its closed points. Fix a commutative group scheme $H$ over the curve.
`CurveFrame.OrdinaryPlaces` takes an ordinary local chart over each field
$F_x=\kappa(x)((t))$ and an identification of its torus with the generic
fibre of the pullback of $H$ to the disc. At all but finitely many places
it assumes the chart embedding into the ambient group extends to a
universally closed map into the ambient model, with the compatibility of
`OrdinaryPlace.ExtendsToModel`.

## Construction

Take a choice of branches `B`, specifying the degree as $n_x+1$ and the
first embedding of the residue field into $\bar k$. Via this embedding
$\bar k$ is an algebraic closure of $\kappa(x)$ by algebraicity in the tower.
`point` applies the single-branch equivalence of `OrdinaryPlace` with these
coefficients. `coordinates` constructs `OrbitCoordinates` for the ordinary
indexed orbits. Its Frobenius identity is the single-branch return formula,
and the comparison with the integral subgroup holds on the given cofinite
set by the model extension test. Thus the construction of the full cyclic
coordinates in `CurveOrbitCoordinates` applies to these local groups.

## Extended local points

`toLocal` is the map of spectra induced by coefficient extension from $F_x$
to $\bar k((t))$ at the first embedding. `toCurveGroup` maps the local torus
to $H$ via the generic identification and the disc projection. For a
rational local point $t_x$, `point_extend` identifies the map to $H$ of
its completed extension with the composite of `toLocal`, $t_x$, and
`toCurveGroup`. This follows by composing `OrdinaryPlace.point_extend` with
the first pullback projection.

For $H$ affine over the curve, assume the curve is separated and its
geometric base change is integral and Noetherian, with the geometric group
smooth. Consider a restricted tuple whose entries at each place are all the
completed extension of the same $t_x$. `principal_diagonal` says it is
principal exactly when a single section at the geometric generic point
induces the preceding maps to $H$ on every branch. Indeed the branch maps
of this section are given by `BranchChoice.chart_rational`. Equality of
these maps is equivalent to equality of the loops by injectivity of the
base-change equivalence and extensionality over the base. The result then
follows from `OrbitCoordinates.principal_iff`.
