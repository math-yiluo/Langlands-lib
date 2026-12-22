# Rational normalization of the local orbit sum

Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 12–13, (1.4) and (1.6), and §2, p. 25, (2.8), uses the same summation rule for the invariant and endoscopic coefficients. Let $s$ represent a global rational class in the quotient group, with full centralizer $C$ and identity component $C^\circ$. For a local descendant with compatible conjugation action, `LocalDescendant.normalizedRationalOrbit` is the operation

$$
 f\longmapsto\frac{1}{|C(F)/C^\circ(F)|}
 \sum_{b\in \mathcal O_S(a)} f(b).
$$

Here $\mathcal O_S(a)$ is the orbit under the product of the **local** rational component groups. `invariantOrbitSum` counts distinct unipotent labels in the specified component of the distribution basis. The denominator uses the quotient of **global** rational point groups. The formula accepts a function on the full invariant basis. The two applications use `C.aEll` and `C.aEndEll` for the descendant's coefficient families `C`. The ellipticity and level indicator is a separate multiplier.

This operation permits the global representative and the local point to be specified independently. For the connected case, `normalizedRationalOrbit_of_connected` requires the local tuple to be the localization of the representative. `connected_localCentralizer` uses the base change isomorphism for full centralizers and preservation of connectedness under extension of the field. Thus each local orbit is a singleton. The global rational component group injects into the points of the component scheme, which are trivial in this case, so the result is $f(a)$.

Equality for two labels in one orbit follows from equality of the underlying sums. If every index of the orbit is admissible and belongs to the extended elliptic set, `normalizedRationalOrbit_comparison` applies the invariant part of the descendant's elliptic comparison term by term. It assumes this comparison on the descendant and makes no comparison assumption on the ambient coefficients.
