# Transfer of exponent signs to connected limits of discrete series

For parameters $\lambda_1,\lambda_0$ on a compact Cartan,
`HasSignedSeedNumerators` requires a numerator expansion with parameter
$\lambda_1$ after simultaneous transport to each theta-stable Cartan.
At a regular point $k\exp d$ with $k$ compact and $d$ split, every nonzero
coefficient must have nonpositive real rate on $d$ when the corresponding
Weyl element acts on the transported $\lambda_0$. Here the Weyl indexing
uses the inverse action. The transport must preserve compact coroot data
and give the specified central character at $\lambda_1$.

This is the input from the real-wall comparison in the argument for Knapp,
*Representation Theory of Semisimple Groups* (1986), printed pp. 434–436
and 462. The two results below are conditional on this sign input.

* `hasNonpositiveCartanExponents_of_signedSeed` takes a fixed tensor
  character and a family of central projectors. For each Cartan choose
  simultaneous transport of weights and coroot data, then fix a sorting
  element and weight bases. The lowest weight of the irreducible tensor
  factor gives the unique shift basis. Evaluate the signed expansion at
  the compact and split parts of each regular point. By
  `exists_nonpos_cartanSliceNumerator_of_wallShiftBasis`, central projection
  can only retain indices supported by the original numerator. Its target
  exponents are exactly those for which the input gives the sign bound.
* `hasNonpositiveCartanExponents_of_seedComparison` specializes to a limit
  of parameter $\lambda$ and a local regular trace density. Use the fixed
  discrete-series character of parameter $\lambda+\mu$ and projectors
  from `ConnectedLimitSeedProjectors`. The sum is regular and dominant
  with the prescribed positive system. Both parameters are imaginary on
  the compact Cartan. `DiscreteSeriesSeedNumerators` supplies the regular
  orbit expansions. Thus the comparison is needed only for a function with
  these expansions, a polynomial Weyl bound and a regular Casimir
  representative. Applying the first result gives the exponent condition
  of `ConnectedLimitCartanBound`, with a single finite Weyl index set and
  exponent family per Cartan.
