# Product bases on a Levi interval

J. Arthur, *A stable trace formula I. General expansions*, §2,
pp. 30–32, uses products of indices and projection of elliptic
support in changing the set of places. The orbital measure ratios
of §1, (1.4), and the transferred orbital expansion in §8, (8.1),
enter at the added places. `BasisData` collects sufficient geometric
conditions for this use of the products in a resolved system.

For a case in the system, `RawFamilies.basisOfData` takes the
restriction of the two rational unipotent series with unit scaling.
It applies the class and label equivalences on the unipotent part
and uses the separate rational representative hypothesis
`RemainingElliptic` elsewhere. This gives projection of elliptic
support. Independence on the added places follows by restricting to
finite Hecke tests and using the centralizer quotient measures.
Independence allows interpolation on the finite sets of added
classes in `TensorPart`, hence ordinary basis coverage. The finite
transfer blocks give the spanning property by a rank comparison.
In the quasi-split case the height maps give regular class coverage,
and the mass normalization on each required fibre gives the measure
product and hence the factorization of regular orbital integrals.

`RawFamilies.productsOfData` applies this argument to the ambient
group and to every proper Levi in `LeviData`, using the given
membership of those Levi cases. It retains the inclusions of the
finite Hecke spaces and the supplied ordinary weights and stable
coefficients in `HeckeProducts`. The construction is conditional on
the conjugacy measure, unipotent class, label equivalence, raw lift,
factorization and restriction statements. It presupposes the
enlargements and their `BasisData`. The analytic expansions and
relations between the coefficients require further hypotheses.
