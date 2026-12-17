# Finite covering factors in local trace models

Let $C$ be a trace cover of rank $r+1$ and let $d_z$ give a component
at each place in a finite set $V$ of finite places. Write $A_z$ for
`C.tracePlace (d z)`. Fix a global central character $\Omega$, corrected
outside places `hδ` with exceptional set $T_0$, a finite enlargement
$T\supseteq T_0$, Borel Haar measures on the local centres and positive
selected scales $b_z$.

`RealizedCoverBlockStatement` asserts that there is a finite list of distinct
finite places containing $T$, with trace charts and a common scalar $a\ne0$.
For any finite right invariant quotient measure and any summand $X$ of
`hδ.traceIndex` with central action $\Omega$, there are genuine local terms
$q_z$ giving isotypic models of $X$. Their unitary central characters are
`kpFixedCentreRestriction` of $\Omega$. For every family $x_z$ of test pairs,
use `selectedCover` at $V$ and `correctedCoverUnit` elsewhere at finite
places. The chosen charts give a `DistributionBlock` with product

$$
 a\prod_{z\in V} A_z.\mathrm{cover}(q_z,x_z).
$$

The terms may depend on $X$ and are fixed as the tests vary. There is no
restriction on the infinite factors of the family in this calculation.

This is a specialization of `CorrectedPlaces.exists_distributionBlock`.
The proof of `realizedTerm` uses `exists_finiteTraceModel` and
`kpTraceIsotypic` to get a genuine unitarizable irreducible model. The
central action on any nonzero vector identifies the character from
`unitarizableCentralCharacter` with the restriction supplied by
`HasKPCentralAction.finite_scalar`. Then `kpIsotypicCharacter_eq` evaluates
the isotypic distribution on every covering test. The proof of
`realizedCoverBlock` takes the Haar measures of the $A_z$, chooses these
models simultaneously and applies the distribution identity factor by
factor in `isotypicProduct`.
