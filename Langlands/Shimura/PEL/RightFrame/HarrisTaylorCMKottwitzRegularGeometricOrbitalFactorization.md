# Three-place factorization of a Harris geometric term

`RegularGeometricOrbitalFactorizationStatement` gives the ordinary geometric
term at a rational lift with split test at infinity, at \(p\), and away from
\(p\). It assumes second countability of the finite adelic group, finiteness
on compact sets of the ambient and centralizer factor measures, and right
invariance of the centralizer factors. The three factor quotient measures
satisfy the corresponding Weil integral formulas. The ambient measure is
the transported product, and the geometric bundle's centralizer measure
must equal the exact transported product of the supplied centralizer factors.

The term is the counting-normalized rational quotient mass times the three
ordinary orbital integrals. The mass enters through `ENNReal.toReal`, which
sends infinite mass to zero. The tests are arbitrary complex-valued functions,
and the orbital integrals use total Bochner integration, which gives zero for
nonintegrable descended functions. At infinity the test on the slice uses the
positive split scalar of the rational lift, as in `orbitTest`.

The proof `regularGeometricOrbitalFactorization` first combines the two
compatible finite quotients using `splitFiniteOrbitalMeasure_isCompatible`.
It then combines the finite and real quotients using
`realFiniteOrbitalMeasure_isCompatible`. Uniqueness of the compatible quotient
for the supplied centralizer measure identifies this product quotient with the
orbital measure of the geometric term. The two applications of the orbital
product formula give the three integrals, with the original rational covolume.

This is the product-measure computation for an ordinary rational geometric
term in Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), equation (4.1), p. 660.
Equations (5.1)–(5.2), pp. 661–663, give the broader application to the count
comparison using twisted and stable orbital integrals.
