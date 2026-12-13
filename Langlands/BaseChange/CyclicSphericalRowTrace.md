# Spherical traces for rows of size one

`CyclicSpherical.rowTrace` evaluates the ordinary trace of the centered cyclic product with each Steinberg factor of rank one. On $\mathrm{GL}_1$, every element is regular elliptic, so the Steinberg character has local value one everywhere. The unramified twist multiplies this by its determinant character. A rank-one matrix is scalar, and the half modulus is trivial on scalars. The spherical principal series section for the same parameter therefore has exactly these local values. Integrating a test against them identifies the twisted representation's ordinary trace with the Satake character.

The ordinary induced trace formula reduces the cyclic product to a distribution on its row Levi. Expand the spherical constant term by `blockSatakeConcatenation`. On each tensor term the distribution is the product of the preceding rank-one traces, using mass one on all integral subgroups. The Satake parameter is thus determined by the product of the Euler polynomials. As the powers of a primitive $r$-th root give all the $r$-th roots, that product is $1-X^r$.

`rowTrace_eval` packages this calculation with a chosen Satake character. `rowEval_transfer` compares this polynomial with the degree-$r$ expansion of $1-X$, the polynomial for the product of degree one and rank one over the extension. The defining property of the Hecke homomorphism gives equality of the two ordinary traces.

This argument is an internal step in the spherical trace computation of J.-L. Waldspurger, [*Sur les intégrales orbitales tordues pour les groupes linéaires, un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5), VIII.2–3, printed pp. 892–894. The comparison is used in `CyclicInductionSphericalSlopeTrace`.
