# Spherical expansions by summation over cuspidal fibres

The construction is internal to `KPInvariantSpectralExpansionStatement`. Its two Hecke sums allow zero coefficients away from the specified cuspidal singletons and their fibres. This makes it possible to build the two sums after separating a signed comparison. The input to `KPSphericalCuspidalFamily.exists_satakeExpansion` is a summable family $b$ supported on a union of compatible fibres. The output is a `KPFiniteSatakeExpansion` with linear coefficients $l$ satisfying

$$
l(D_i)=\sum_{x\, :\, L(i,x)} b(x), \qquad l(D)=0\quad (D\notin \{D_i\}).
$$

Here `datum` is the singleton $D_i$ of the cuspidal class represented by $i$. The result leaves the computation of these fibre totals and the summability of $b$ to a separate argument. It does not assert an invariant trace identity.

## Proof

* `datum_eq_iff` identifies equality of singletons with equality of the whole systems $p_i$ of Satake parameters off $V$. In one direction transport both presentations to the same realization using `CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff`. Apply `spectralSystem_eigenvalues_eq` place by place. In the other direction use `KPSphericalCuspidalFamily.isobaric` and `KPHasIsobaricParameters.unique`.
* `CompatibleFibres` requires that intersecting fibres have equal systems and equal systems have equal fibres. Thus one can send $x$ on a fibre to its unambiguous singleton $\delta(x)$ and send the other indices to the empty multiset. The inverse image of $D_i$ is exactly the fibre of $i$.
* Extend $D_i\mapsto p_i$ to all isobaric data by the constant parameter with all entries one. `satakeCharacter` realizes every resulting parameter. For the prescribed systems `KPUnitarySatakeParameter.bound_star` gives an integral bound and compatibility with adjoints. Enlarge the bound by the absolute value at the extra parameter, which is fixed by conjugate inversion and so respects adjoints by `isSatakeCharacter_adjoint_iff`. This also works for an empty family.
* Give $x$ the parameter and character of $\delta(x)$. For every finite product of tests, uniform bounds give summability after weighting $b$. Regroup by $\delta$ using `HasSum.tsum_fiberwise`. Each character product is constant on the fibre and factors out, leaving $l$ independent of the tests. The auxiliary index is empty. The proof first allows any local fields realizing the given spectra unitarily, then uses `KPSphericalCuspidalFamily.unitary` at the actual completions.
