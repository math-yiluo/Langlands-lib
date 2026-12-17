# Root valuation strata over extension fields

The finite-level description in Goresky–Kottwitz–MacPherson,
*Codimensions of root valuation strata*, Theorem 8.2.2(1), p. 19,
is used on geometric points in the incidence argument of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §5.7, pp. 102–104.
The statements here make the change of coefficient field explicit.

`CartanExtensionStatement` says that the codimension of the fixed
space is unchanged by extension of the coefficient field. A twisted
basis extends with the same shifts, giving the same membership test on
jets with values in the larger field. For compatible generators, the
twisted polynomial map extends by mapping coefficients. These are
linear algebra and polynomial substitution assertions. In lattice
coordinates the Weyl action is given by an integral matrix, so one
can extend an eigenbasis coordinate by coordinate.

`GeometricJetsStatement` compares two algebraically closed fields in
good characteristic. Nonemptiness of a stratum is equivalent over the
two fields. Indeed one can test it by the finite system of equalities
and inequations on the twisted source at a sufficiently high level.
For a nonempty stratum at each $N>2e$, an arc over the larger field
belongs to the stratum there precisely when the scheme point of its
jet lies in the base jet locus. This uses the lifting description of
geometric image points and the unchanged value of the index $e$.
