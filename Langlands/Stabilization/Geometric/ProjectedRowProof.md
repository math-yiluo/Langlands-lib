# Proof of the projected row formula

`Langlands.Stabilization.Geometric.projectedRow` proves
`ProjectedRowStatement`. The notation is that of the statement page:
$e_b$ is the basis label of $c_b$ and $q_b$ the enlarged orbital label
of the product class of $c_b$ and $d_b$.

First, `productClass_eq_iff` compares `pair_orbital` and `pair_eq`.
Both express the same element as a single basis vector with coefficient
one. Their labels agree, and injectivity of `Indexed.product` then gives
\[
 q_b=e\times k\quad\Longleftrightarrow\quad e_b=e\ \text{ and }\ d_b=k.
\]

`row_unrestricted` removes the restriction to the elliptic set from the
sum over $k$. A nonzero summand forces the coefficient to be nonzero,
so the enlarged product is elliptic by `EllipticInputs`. It occurs in
the support of `pair e k` by `pair_eq`, which exhibits $k$ in the
required set.

Substitute the projection hypothesis and filter the family first by
$e_b=e$ and then by $d_b=k$. Within the second filter one may replace
$R(k)$ by $R(d_b)$. A nonzero inner sum has a contributing $b$, hence
$k$ lies in the finite range of $d$. The lemma `finsum_sum_filter` sums
the fibres and gives the row formula.

Finally `contract_rows` multiplies by $l(e)$, including the case where
this scalar is zero. Every nonzero product has $e$ in the finite range
of $b\mapsto e_b$. A second application of `finsum_sum_filter` gives
the asserted finite sum.
