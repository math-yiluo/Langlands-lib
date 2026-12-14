# Counting exponents by regular tests

Flicker and Kazhdan use regular weights at an additional unramified place in §§19–20 of *Metaplectic correspondence* (1986), pp. 84–86. The following consequence of a regular comparison retains the dimension of each Jacquet multiset. It discards the parameter information that would be needed to distinguish different spherical representations at that place.

`HasKPMassComparison` is the weighted sum identity for the cardinalities, with an arbitrary type of multiset entries. It expresses the degree zero moment comparison for both scalar roots and tuples.

`hasSum_kpMultisetCard` considers a family of finite multisets of nonzero complex numbers with complex coefficients. The index `none` is the source. Assume that only finitely many indices have both a nonzero coefficient and a nonempty multiset, and that weighted power sums agree for all positive integers. Then the weighted multiset cardinalities agree. Indeed the union of active roots is finite. Starting with zero, replace a polynomial $f$ by $f(X)+(X-Xf(X))/a$ when adjoining a root $a$. This preserves its zero constant term and its value one at all earlier roots, and gives value one at $a$. The formal induction carries the comparison for every monomial multiple of the polynomial. Evaluating the resulting polynomial therefore counts every root with its multiplicity.

`HasKPRegularWeightComparison.mass` uses the ray of positive multiples of $(r,r-1,\ldots,0)$. Every character value on its generator is nonzero. Interpolation gives the weight of the entire multiset even though a test at the zero weight is not assumed. No agreement of central restrictions or Weyl orbit description enters this argument.

`HasKPRegularProductComparison.mass` establishes the required finiteness for each product of free tests from a uniform bound on the multiset sizes. It uses the comparison with compact open units and the positive integral power trace argument of `KPFixedCentreRegularRay`. The conclusion is a product trace identity with each selected term multiplied by its multiset size. The underlying regular test comparison remains a hypothesis.
