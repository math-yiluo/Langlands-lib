# Equivalence of the two temperedness conditions

`temperedLpXi` proves `TemperedLpXiStatement` by applying
`temperedLpXiReduction` with the integrability and inversion symmetry
of the elementary spherical function on \(^{0}G\).

`sphericalXiLp` supplies \(\Xi\in L^p(^{0}G)\) for every \(p>2\).
The proof uses the Haar mass bound for Cartan shells with any
exponential rate above two and spherical decay on them with any rate
between zero and one. Choosing rates with \(p\) times the decay rate
above the mass growth rate gives a summable bound. The \(\Xi\)
condition on matrix coefficients then gives the \(L^{2+\varepsilon}\)
condition by domination.

`RealReductiveGroup.sphericalXi_inversion` gives inversion symmetry on
the whole inner-type group, hence on \(^{0}G\) by the subgroup inclusion.
The reduction uses the spherical product identity and this symmetry
in the convolution moment estimate, then uses compact orbit
reproduction to bound the \(K\)-finite coefficients by \(\Xi\).
This yields the converse implication.

The comparison corresponds to (a) \(\Leftrightarrow\) (d) in Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 8.53.
The coefficient estimate uses the approach of Cowling, Haagerup and
Howe, *Almost \(L^2\) matrix coefficients* (1988), Theorems 1 and 2.
