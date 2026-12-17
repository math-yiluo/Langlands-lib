# A maximal exchange of two general linear blocks

The model is AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §2.2, Lemma 2.2.1 and its proof,
p. 39. Work over a `PadicField` with residue cardinality $q$. Write
$P(s)$ for the evaluation of `L 0 1` at $q^{-s}$ and $D(s)$ for the
corresponding evaluation of `Pd`. The intended pairs are
$\pi_1\times\pi_2^\vee$ and $\pi_1^\vee\times\pi_2$, respectively.
Thus $P$ and $D$ give reciprocals of local $L$-values.

On `line z` the two exponents are $(z,0)$. The inversion set of `swap`
is the singleton $\{(0,1)\}$, so `normalizer_eq` gives the quotient of the
Library's normalizing numerator and denominator as
$$r(z)=\frac{P(1+z)}{P(z)\epsilon(z)}.$$
Here $\epsilon$ is the monomial with data `e 0 1`. The coefficient expression
`gamma` is $\epsilon(z)D(1-z)^{-1}/P(z)^{-1}$. The identification of the
actual coefficient germ with this expression is a hypothesis. This step of
the source uses Shahidi's formula and local factor comparisons. The Lean
argument uses Rankin–Selberg polynomials and does not establish the comparison
with Shahidi or with Artin factors.

For a nonzero first polynomial the zeros of $P(z)$ are isolated. On a deleted
neighborhood of zero, `cancel` cancels $P(z)$ and the nonzero epsilon monomial.
If $D(1)\ne 0$, `analytic_extension` constructs the holomorphic representative
$P(1+z)/D(1-z)$ of the product germ. `product_limit` follows by continuity.
In particular, this argument makes no assumption that $P(0)\ne 0$ and uses
no pointwise value at zero of the possibly singular quotient defining $r$.

For `twoBlock N k hk hkN`, the block sizes are $k$ and $N-k$.
`shifted_ne_zero` uses the inversion-pair factor relation and a separate
$L$-polynomial for the dual pair. Smooth contragredients of the irreducible
tempered blocks are irreducible tempered, and $q^{-1}$ lies in the open unit
disc. Applying `TemperedStrict.isBlockPairLPolynomial_poleFree` twice gives
$P(1)D(1)\ne 0$. In particular the polynomial for $P$ is nonzero.
`tempered_limit` therefore gives $P(1)/D(1)$, the dual-pair $L$-value at one
divided by the original pair's $L$-value at one. The ratio need not be one
for an arbitrary maximal step.
