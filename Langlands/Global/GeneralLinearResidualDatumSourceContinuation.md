# The completed block swap with the original section coefficients

Let the two ranks be $r+1$ and $t+1$ over a number field $F$ with compact
adele quotient. As in `IsSwapSourceExpansion`, the presentations $D,D_d$
are for $T$ and the dual realization of $T'$. The maps $e_0,e_1$ identify
the infinite block models on $K$-finite vectors with the corresponding
place subspaces. The field and the presentation carriers are in universe zero.

## One choice of coefficients

`HasSwapSourceContinuation` combines three assertions at a scheme point $g$.
There are finitely many tuples of finite and infinite section vectors and
linear maps from the tensor product over $S$ to the global pair space,
together with a meromorphic function $M$, such that

* the vectors and maps recover the section $\varphi$ at parameter zero
  for every semilocal and infinite argument over the finite base determined
  by the adelic matrix of $g$, as in `IsSwapSourceExpansion`,
* $M$ agrees with the standard integral along the block line at $g$ for
  $\operatorname{Re} z>\sigma$, as in `IsBlockSwapLineContinuationAt`, and
* `blockSwapCompletedNormalizedValue M Λ E` equals $\kappa_0$ times
  `blockSwapGlobalNormalizedValue` as meromorphic germs, using those very
  vectors and maps at the adelic matrix of $g$.

Here $\Lambda,E$ denote the completed pair function and the epsilon factor
in the application below. The germ identity allows exceptional values of the
chosen representatives. In particular it does not evaluate them at zero.

## Existence and proof

`exists_swapSourceContinuation` assumes a finite pair factor choice, a set
$S$ containing the exceptional places of $D$, the presentation of $T'$
and $D_d$, irreducibility and admissibility for $D_d$ on $S$, a section
spherical outside $S$, the corresponding finite rectangular measures,
infinite Haar measures and the joint flat factorization. It also assumes
standard normalized infinite presentations for the specified parameters
and units, admissible permuted modules, a meromorphic completed pair
function with the specified archimedean product, and a partial pair function.
The second block parameters enter that product and $E$ by duality.

It gives normalized presentations at $S$ and at infinity, regular on their
respective lines in a common far right half-plane. Each finite constant
satisfies `IsSwapCharacterFactor` for the first block and the second rank.
At infinity the positive constants $\kappa_i$ scale self-dual measures to
the given ones. A nonzero $\kappa_0\in\mathbb R_{\geq 0}$ and a threshold
$\sigma$ work for every $g$ integral outside $S$. Only then are the
coefficients and $M$ chosen.

The proof refines the argument of
`blockSwapCompletedNormalizedValue_meromorphicEq_of_isIntegralOutside`.
`exists_swapSourceExpansion` supplies both the section formula and the
omitted-factor comparison. The maximum of its bound and the integral,
outside-factor and continuation bounds gives a half-plane where both
factorizations of the integral apply. The omitted denominator times the
completed function agrees meromorphically with the partial function.
The denominator is nonzero as a meromorphic function and the epsilon
product is analytic and nowhere zero. Together with meromorphy of the
local product these facts give the last identity by
`blockSwapCompletedNormalizedValue_meromorphicEq_of_eq`, leaving the
section formula unchanged.
