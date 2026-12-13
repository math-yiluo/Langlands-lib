# Extension of idelic characters to the adelic center

`adelicCentralCoefficient` is the inclusion of the coefficient group into
the center of the Kazhdan–Patterson adelic extension. The central character
relation of Flicker and Kazhdan, *Metaplectic correspondence*, §6, motivates
prescribing the values of a character both on these coefficients and on the
corrected scalar powers from `KPTraceAdelicScalarPower`.

`exists_unitary_adelic_central_character` treats positive rank, the given
Steinberg coefficient formula and rational splitting, Hausdorff local covers
with locally homeomorphic projections and lifted levels open almost
everywhere. Let $\omega$ be a continuous unitary character of the ideles
trivial on principal ideles, positive real scalars and the inserted local
$n$-torsion at every place. For any coefficient character $\epsilon$, there
exists a continuous unitary character of the entire center that restricts to
$\epsilon$ on the coefficients, kills the intersection with the automorphic
subgroup and has value $\omega(x)$ on the corrected scalar power of $x$.

The proof applies `exists_continuous_character_of_compact_representatives`
to the product of the coefficient group (given the discrete topology) and
the ideles. The kernel condition follows from
`adelicCoefficientScalarPower_automorphic`. The compact representatives,
closedness and continuity are those of `KPTraceAutomorphicCentreTopology`.
For the local hypothesis, `kpCenterInfiniteProjection_small` supplies the
small subgroups. Insert the nearby archimedean root from
`kpCenterInfiniteProjection_local_lift` with finite component and coefficient
both equal to one. This proves `exists_adelic_central_extension` without a
unitarity hypothesis.

For each central element $z$, its projection is a scalar $x$. Dividing $z^n$
by the corrected power of $x$ gives a coefficient. Thus the norm of the
character value on $z^n$ is one when $\omega$ is unitary, since coefficient
values have finite order. Positivity of $n$ gives the same conclusion on $z$.
