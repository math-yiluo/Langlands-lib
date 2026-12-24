# Ordinary comparison by masses of completed Lie cosets

`Langlands.Ngo.OrdinaryCosetMassStatement` is an internal reduction of the comparison in Ngô, Theorem 1.11.1, using the normalization of Proposition 8.2.5. It combines the field change in `OrdinaryCup`, the actual coset formula in `CompletedCosetMass` and the intrinsic exponent in `OrdinaryNormalization`.

Fix a lift of geometric Frobenius and use the completion of the maximal unramified extension. Take smooth ambient group models and smooth integral centralizer models $M,N$, all with connected special fibres. `IntegralConjugation` requires the integral centralizer points over the completed ring to fix all cosets passing the integral Lie test. This is imposed on both sides. `CosetFibre` records an action on those cosets by the quotient of centralizer points by integral points, a compatible Frobenius permutation, the two formulas on representatives and coordinates on the Frobenius coinvariants of the quotient.

There are such fibres on the two sides, chosen before any Haar measures. If their twisted groupoids have finitely many isomorphism classes, the groupoids are finite in the sense needed for their cardinalities. For every matching pair of Haar measures and every isomorphism from the ambient orbit field to the canonical separable closure, the full ordinary comparison is then equivalent to

$$
\frac{\#_{\xi^{-1}} A}{\operatorname{vol}_{dt} M(\mathcal O)}
= q^{r}\frac{\# B}{\operatorname{vol}_{du} N(\mathcal O)}
$$

for all `IsCompletedParameter` points $\xi$ for that isomorphism. Here $q$ is the size of the coefficient field, $r$ is `OrdinaryPair.exponent`, and both counts include automorphism denominators. The left weight uses the inverse point on the chosen coinvariant coordinates. The right count has trivial weight.

The reduction constructs a choice of coordinates. It does not identify them with a geometric component map, prove finiteness of the sets of isomorphism classes or establish the displayed identity. There is no requirement that the volumes agree or that either integral model be a neutral Néron model.
