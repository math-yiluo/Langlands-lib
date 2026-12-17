# The inversion product along a line

AGIKMS, arXiv:2410.13504v3, Lemma 2.2.1 on p. 39 and §2.4 on
pp. 42–44, combine maximal exchanges into a product over inversions.
`BlockLine.product_limit` gives the limiting scalar for an arbitrary
permutation of p-adic GL blocks and any list enumerating its inversions
once each. The blocks are irreducible tempered. This calculation uses
the automorphic pair factors and treats the Rankin–Selberg expressions
as functions. Identifying the actual step coefficients with those
expressions is a separate input to an operator comparison.

Set $s_i(z)=d_i z$ and $x_{ij}=s_i(z)-s_j(z)$. The slopes are complex,
with $d_i\ne d_j$ required only for inversions. Let $L_{ij}$ and $D_{ij}$
be the reciprocal polynomials for $\pi_i\times\pi_j^\vee$ and
$\pi_i^\vee\times\pi_j$, respectively, and let $\epsilon_{ij}$ be the
monomial for the first pair. With $x=x_{ij}$, `coefficient` is the
polynomial gamma expression
$$
\epsilon_{ij}(x)\,L_{ij}(q^{-x})/D_{ij}(q^{-(1-x)}).
$$
It is meromorphic by composition with the linear difference.
`normalizer_eq` distributes the quotient of `normalizingNumerator`
and `normalizingDenominator` into the product of the two-block factors
$$
L_{ij}(q^{-(1+x)})/(L_{ij}(q^{-x})\epsilon_{ij}(x)).
$$
The formulas use totalized division in Lean. Cancellation of the
unshifted polynomial takes place on a deleted neighborhood of zero.

`difference_tendsto` uses the nonzero slope difference to map a deleted
neighborhood into a deleted neighborhood. Thus `factor_limit` follows
by composing `TwoBlock.product_limit` with the difference. For
`product_limit`, existence of a `PairTable`, symmetry and uniqueness
identify the two polynomials with the forward and reversed entries.
Nonvanishing at $q^{-1}$ ensures that the forward polynomial is nonzero
and that the shifted dual denominator is nonzero. Multiplying the
individual limits and rewriting the list product as a finite set product
gives
$$
\lim_{z\to0}\left(\prod_{(i,j)\in\operatorname{inv}(w)}C_{ij}(z)\right)r(z)
=\prod_{(i,j)\in\operatorname{inv}(w)}L_{ij}(q^{-1})/D_{ij}(q^{-1}),
$$
where the quotient on the right is taken inside the product. No
stabilizer hypothesis is needed for this limit.
