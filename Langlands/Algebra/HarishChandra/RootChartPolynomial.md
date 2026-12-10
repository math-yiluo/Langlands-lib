# Polynomial reconstruction from the Cartan chart

The proof uses the rank-one extension step in Chevalley restriction. See
P. Etingof, *Representations of Lie Groups*, MIT 18.757, Lecture 10,
for the reduction to the opposite-root \(\mathfrak{sl}_2\) calculation.

`LieRootChart.Data.exists_homogeneousPolynomial` evaluates the prescribed
homogeneous polynomial on the full formal Cartan chart. For each root factor,
it compares that value, over the fraction field, with a chart that omits its
opposite-root pair. The comparison puts each coefficient in the polynomial
ring. Scaling every coordinate gives the total degree, and scaling only the
root coordinates identifies the degree in those coordinates with the series
index. The resulting finite sum evaluates to the original formal value.
