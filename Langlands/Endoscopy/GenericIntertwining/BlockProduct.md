# The scalar for a block permutation

AGIKMS, arXiv:2410.13504v3, §2.4, pp. 42–44, compare the inversion
product with one under ordinary and twisted stability. This module
calculates its analogue for the p-adic GL pair factors used by
`NormalizedIntertwining`. Let $w$ permute the blocks of an irreducible
tempered inducing datum $\pi$. The polynomials $L_{ij}$ occur in
`IsInversionPairFactors`, together with the epsilon factors, and $D_{ij}$
are polynomials for $\pi_i^\vee\times\pi_j$. They are required only at
inversions. The scalar `blockRatio` is
$$
A_{ij}=\frac{L_{ij}(q^{-1})}{D_{ij}(q^{-1})}
=\frac{L(1,\pi_i^\vee\times\pi_j)}{L(1,\pi_i\times\pi_j^\vee)}.
$$
Here the subscripted functions on the left are reciprocal polynomials.
The epsilon factors do not enter this ratio.

`PairTable.ratios` compares with the table $P$ on all ordered pairs.
Uniqueness identifies $L_{ij}=P_{ij}$ and, by `PairTable.swap`,
$D_{ij}=P_{ji}$. Tempered nonvanishing makes each
$W(i,j)=P_{ij}(q^{-1})^{-1}$ a complex unit. Thus the inversion product
of $A_{ij}$ is the complex value of `InversionProduct.ratios w W`.
The table needed in each application exists by `PairTable.exists_of_tempered`.

* `PairTable.stable` uses rank isomorphisms $\pi_i\simeq\pi_{w i}$.
  Transport and uniqueness yield $W(w i,w j)=W(i,j)$, so the ordinary
  inversion product equals one.
* `PairTable.twisted` assumes `PinnedPairTransport`. With $r$ the reversal
  and $\theta$ pullback by the pinned twist, the matching is
  $\pi_i\simeq\theta\pi_{r(w i)}$. Transporting $P_{ij}$ through these
  isomorphisms and $P_{r(w j),r(w i)}$ through the pinned twist gives the
  same ordered pair of representations. Uniqueness gives
  $W(r(w j),r(w i))=W(i,j)$. The twisted inversion identity gives one.
  The rank equality is part of each `RankIso`. There is no requirement
  that the original block shape be invariant under reversal alone.

The twisted result is conditional on the stated local transport. These
are scalar identities and presuppose no operator factorization.
