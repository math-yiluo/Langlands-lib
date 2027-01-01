# Adelic summation from stable unipotent sources

This gives a sufficient set of source and transfer data for the
regrouping of the invariant coefficient in James Arthur, *A stable trace
formula II. Global descent formulas*, §2 (2.8), p. 25, and §6
(6.6)–(6.9), pp. 79–82. The unipotent sources use the coefficient
recursion of *A stable trace formula I. General expansions*, (7.3),
p. 94. All coefficient cases here use the small universes of the dual
comparison in `AdelicParameterWeight`.

For a noncentral label, `Presentation.comparison` applies strict
induction to the measured descendant. Noncentrality passes to the
orbital representative because the semisimple parts agree. The derived
dimension then drops by `descendantDimension`. A raw family presents the
central torus as a kernel. Replacing that torus by the kernel in
`InductionHypothesis.strict_of_raw` gives elliptic comparison, including
the support assertion needed to recover the residual source indices.

`MeasuredOrbit.SourceParameters` chooses a rational anchor for each
adelic class. At an anchor with a bounded representative it supplies the
parameter terms with their factorization and stable unipotent labels.
Each rational class over that anchor has a measured presentation, a
correspondence from its full source set to the common parameter terms,
and the transfer identities of `UnipotentSource.Correspondence.Transfer`.
These identities concern the values of the measured transfer rows. They
include the equal division by the order of each matched fibre.

There is no separate finiteness hypothesis on the parameter support.
`finite_coeff` bounds the support of the pairs $(j,u)$ by the image of
the finite source support under the correspondence, using surjectivity
onto those pairs and transport of stable coefficients. Projection to $j$
then bounds the support of the reference values, since each reference
value vanishes when all its unipotent coefficients vanish. For this bound
it suffices to take the presentation over the anchor itself.

`parameters` uses this bound to form `AdelicParameters`. For each
rational class `assignments` takes the measured finite rows of its
presentation and uses the source fibre count to normalize their sum.
With a `MassLabel`, strict induction in the same system, and simply
connected derived group of the quotient, `SourceParameters.eventually_sum`
then applies `AdelicParameters.eventually_sum_of_assignments`. For all
sufficiently large sets of places the adelic rows have finite support and
their sum is the invariant elliptic coefficient. The threshold depends
only on the extension. This deduction leaves the construction of the
parameter terms, source correspondences and transfer identities as inputs.
