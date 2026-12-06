# Geometric measures for compact tests on the Harris quotient

`GeometricSide.ofCompactQuotientTest` constructs the rational
representatives and the compatible measures in `GeometricSide`. Its
input is a compactly supported continuous function on
\(G_1 \times G(\mathbb A_f)\) that agrees with the prescribed test at
every conjugate of a rational point. The rational subgroup is discrete
and its left quotient is compact. A compact set of representatives for
that quotient reduces the support condition to finitely many rational
conjugacy classes. The construction lifts their representatives from
the rational subgroup to rational similitudes.

The intersection of the rational subgroup with each centralizer has
compact left quotient in the centralizer. The compact centralizer
measure theorem supplies Haar and compatible quotient measures,
normalized so that this last quotient has volume one. The ambient
measure throughout the construction is the supplied two-sided Haar
measure.

`CentralSimpleUnitaryData.kottwitzGeometricSide` applies this
construction to a Harris division algebra, a real test, and a
finitely supported Hecke coefficient function for a compact open
level. The norm-one quotient comparison supplies compactness and
discreteness. The compact quotient test incorporates the finite
central-character factor so that its values on rational orbits agree
with the prescribed real and finite product test.

This construction supplies the data for the geometric terms in
Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §4, printed p. 660,
equation (4.1). It uses the compatible quotient measure construction
in `CompactCentralizerMeasures` to realize those terms with the
specified ambient normalization.
