# The residue of the rank-two finite Whittaker expression

`kpRankTwoWhittakerResidueStatement` proves Theorem II.3.1 of Kazhdan and Patterson,
*Metaplectic forms*, pp. 130–131, in the formulation of
`KPRankTwoWhittakerResidueStatement`. The inducing character is exceptional and the
cover has parameter zero. The continuation is meromorphic in the root parameter
and the residue uses the factor $z/2$.

## Holomorphy in rank two

The only positive root is simple. On its divisor, the normalized intertwining
operator for the swap fixes the value of the flat family by
`kpNormalizedIntertwiningSimpleDivisor`. The identity operator fixes it by
`IsKPNormalizedIntertwiningFamily.one_flatValue`. Since these exhaust the Weyl
group, at each such point the operators for $w$ and $w(i\ j)$ agree on this
value. This proves the divisor relation directly in rank two.

Existence of the normalized operators then gives the corresponding relation for
coefficients. The divisor pairing theorem combines this with normalized
coefficients and the Hecke pole theorem. Its compatibility condition for chains
of three strictly increasing indices is vacuous. Restricting the pairing to
compact-finite sections gives holomorphy of the normalized constant term by the
continued constant term formula and normalized intertwining holomorphy. The
constant term principle transfers holomorphy to the Eisenstein series.
`kpEisensteinUniformHolomorphyKFinite_of_scalar_on_cover` supplies locally
uniform bounds on the same cover.

## Passage to the finite residue

`kpEisensteinContinuationKFinite` gives the continuation. Equivariance of limits,
exceptional constant term holomorphy and the constant term principle give the
exceptional residue. The uniform bounds enter twice.

* Integration of the continued series gives global Whittaker continuation and
  identifies the normalized limit. Identifying the compact-finite section set
  with its submodule gives the hypotheses for removing the complex Jacquet
  factors, as in `KPFiniteWhittakerContinuationKFiniteFromGlobal`.
* The global kernel comparison uses the bounds along with local regularization
  and detection by the constant term. `exists_longMap_kFinite` gives a linear
  map with the residue kernel. The local spanning theorem and
  `longMap_eq_zero_kFinite` then give the finite-place factorization as in
  `KPExceptionalResidueLocalFactorizationKFiniteReduction`.

`kpRankTwoWhittakerResidue_of_rankTwoInputs` applies these two conclusions to
the product formula. It obtains the meromorphic family agreeing with the finite
expression in a right half-plane and identifies its residue with a scalar
multiple of a translated Whittaker coefficient. Local vanishing gives the
support bound. For a nonzero residue form the factorization gives finite-place
isotypy, hence power-torus equivariance with bounds equal to one outside the
specified finite set. For the zero form the equivariance identity holds with
all its bounds equal to one.
