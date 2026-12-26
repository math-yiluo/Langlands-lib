# Products of singular local coordinates on a central height domain

Arthur's product convention in *A stable trace formula I*, §1,
pp. 16–19, allows local factors other than ordinary orbital integrals.
For the products of *A stable trace formula III*, §3, pp. 39–41,
`HeightGerm` combines local geometric distributions with the family
of ordinary orbit integrals from `HeightOrbits`. It fixes test quotients
$A_w.Q$, filters $L_w$ on their regular indices, and local distributions
$d_w$ annihilating classes with zero germ at $L_w$.

`evaluate` is the linear form on germs along the product filter furnished
by `GermTensor.geometric`. Composing it with the germ of the normalized
ordinary orbital integrals defines `form`. The integral and germ constructions
use algebraic extensions. `form_eq_of_eventually` shows that only the germ
of the normalized values matters. With compatible measure ratios on a set
in the product filter, `form_eq_invariant_germ` expresses the form using
the ordinary invariant basis coordinates there.

For a product family $P$ on the height domain and a tuple $q$ of local
arguments, `Realization` requires local representatives $r_w$ and local
classes $c_w$. The representatives must restrict to the factors of $P$ on
the specified component. The local assumptions on a factor $f_w$ are
absolute convergence and agreement of the normalized integrals with
$A_w.\mathrm{eval}(a_w)(c_w(f_w))$ eventually along $L_w$, together with
$d_w(c_w(f_w))=P.o_w(f_w)(q_w)$. At the distinguished place these
assumptions are required only on the compact subspace.

For compact products, `Realization.regular_product` combines the local
conditions using the product filter. The product quotient measure gives
convergence and factorization of the normalized integrals there. Applying
`evaluate_product` to this germ and then the local identities for $d_w$
gives `Realization.compact`. By `compactFactors` and the compact replacement
of `HeightDomainProducts`, `product` then gives
$$
  \operatorname{form}(P.\mathrm{tests}.\mathrm{prod}(f))
  =\prod_w P.o_w(f_w)(q_w)
$$
for the allowed almost compact representatives as well. `agree_on_span`
proves by linearity that realizations of the same coordinates give the same
values on the product span. `EpsilonData.localLiftsOfHeightGerms` uses this
factorization and the given ordinary and weighted orbital coordinates to
construct the local lifts for these forms.

The result concerns the constructed forms on products. Identifying them
with prescribed singular basis vectors requires compatibility of the basis.
No continuity of the algebraic extensions on all tests is asserted.
