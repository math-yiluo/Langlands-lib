# Rational orbital integrals in Harris quotient coordinates

The geometric term in Kottwitz's (4.1), in §4 of *On the
λ-adic representations associated to some simple Shimura varieties* (1992),
contains an orbital integral on the adelic group modulo the positive split
centre. In the coordinates `QuotientPoints σ`, the rational representative
has components its normalized real point and its finite adelic point. Its
centralizer is the product of the centralizers of those two components.

`KottwitzGlobal.exists_productOrbitalMeasures` applies the identity-twist
case of `Langlands.TraceFormula.twistedOrbitalProduct`. The two local
centralizers are closed. The product quotient measure satisfies the Weil
formula for the product centralizer measure and the product ambient measure.
Integrating `orbitTest` against that quotient measure gives the product of
the real and finite orbital integrals. The scalar in the real test restores
the real component of the rational point before passing to the split-centre
quotient.

`KottwitzGlobal.exists_realFactorMeasure_of_orbitalMeasures` uses the real
centralizer measure in `OrbitalMeasures` with the subtype measurable
structure. Both measurable structures are Borel for the same topology.
Identifying them preserves every set mass and the Weil formula with the
original quotient measure, so the real factor retains its trace-density
normalization.

`KottwitzGlobal.exists_finiteOrbitalMeasures_of_compact` uses the compact
rational quotient to show that the rational intersection in the adelic
centralizer is cocompact. The centralizer is therefore unimodular. Factoring
its two-sided Haar measure gives a two-sided Haar measure on the finite
centralizer, and the quotient existence theorem supplies its compatible
orbital measure for the given ambient finite Haar measure.

`KottwitzGlobal.exists_rationalCovolume_mul_orbitalIntegral_product`
replaces the centralizer measure of a geometric term, as supplied by
`GeometricSide.termMeasures`, by the product centralizer measure.
Haar uniqueness gives the scalar relating them.
Scaling the rational quotient measure by that scalar gives the Weil
formula for the new measure. Independence of the geometric term from the
centralizer normalization then gives its expression as the resulting
rational covolume times the two local orbital integrals.

`KottwitzGlobal.exists_rationalCovolume_mul_orbitalIntegral_of_isConj`
uses the prescribed real centralizer measure at the rational point.
It applies `orbitalValues_conj` to evaluate the real integral at a
conjugate representative with the same positive trace density. It
retains the compatible rational quotient measure and hence identifies the
weight of the real integral as the rational covolume times the finite
orbital integral.
