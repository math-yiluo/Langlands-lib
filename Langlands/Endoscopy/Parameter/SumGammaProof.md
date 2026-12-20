# Multiplicativity of the monodromy and normalized gamma factors

`Langlands.Endoscopy.Parameter.sumGamma` proves
[`SumGammaStatement`](SumGamma.md). A single change of basis taking every
value of the parameter to the given reindexed block diagonal gives both
product formulas at every complex argument. The proof works with the
Weil–Deligne pairs attached to the given parameters.

## From a matrix decomposition to a decomposition of pairs

Write \(P_i\) for the rows of \(g\) indexed by \(e(i,k)\) as \(k\) runs
through the coordinates of block \(i\). The lemma `blockRows` expands the
matrix product using the indexing equivalence \(e\). All summands outside
block \(i\) vanish, leaving
\[
P_i\varphi(t)=\varphi_i(t)P_i.
\]
Evaluating this equality on the graph of the geometric norm diagonal gives
the Weil intertwining relation. On the upper unipotent root subgroup of
\(\mathrm{SL}_2\), `deligneMonodromy_intertwine` differentiates it with
scale factor one to give \(P_i N=N_i P_i\).

In `geometricPair_isIsomorphic_directSum` the map with components \(P_i\)
is a linear equivalence because it applies \(g\), regroups the coordinates
using \(e\), and identifies a finite product with a direct sum. The two
relations above give an equivalence of geometric pairs.
`artinFactorPair_isIsomorphic_directSum` dualizes its inverse and applies
`AssemblyDual.dualDirectSumEquiv` to identify the dual of the sum with the
sum of the duals. This implements the contragredient in `artinFactorPair`,
including the negative transpose on monodromy.

## Computing the products

* `pairL_directSum` evaluates `WeilDeligne.eulerPolynomial_directSum` on
  the inertia-fixed monodromy kernel at \(q_E^{-s}\), then takes the
  reciprocal. Inversion distributes over finite products in ℂ with
  \(0^{-1}=0\).
* `quotientValue_directSum` splits off the first summand using
  `directSumSuccEquiv` and applies `quotientValue_sum` to the determinant
  correction on \(V^I/(\ker N)^I\). In the empty sum every coordinate
  family is empty, so the monodromy map is zero and the correction is one.
* `sumGamma` transports these identities along the pair equivalence.
  Distributing multiplication and division over finite products in
  \(Q(s)L(1+s)/L(s)\), with \(Q\) the quotient correction, gives the
  monodromy identity. No cancellation of Euler values is needed, even at
  zeros of the denominator polynomial at either argument.
* `underlyingClass_of_equiv_directSum` forgets monodromy and uses
  `ExactGrothendieckGroup.ofRepresentation_eq_sum_of_equiv_pi` in the
  coordinates of the finite direct sum. The spectral twist is additive
  on this exact class. `deligneValue_sum` applies
  `NonabelianSystem.valueAddHom` to the twisted sum to obtain a product
  of units. Multiplying by the monodromy identity in
  [`normalizedGamma_factor`](GammaCancellation.md) gives the second
  identity for each character and measure. Both products are one for
  the empty family.
