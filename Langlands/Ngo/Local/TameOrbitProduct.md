# A tame norm over all inertia cosets

The lemma `tameRepresents_deckNorm` computes the two invariants in
[`tameRepresents`](TameTorusQuotient.md) for a product indexed by a finite
sheet group $G$. It supplies the product calculation in the
[comparison of loop classes](../Hitchin/TameNormLoopProof.md).

Write $n$ for the extension degree and let $h$ have order $n$. For a
character $x$, the product is $\prod_{g\in G} a_g^{B_g(x)}$, where each
$B_g$ is an integral linear form. The hypotheses give
$a_{hg}=\sigma(a_g)$ and $B_{hg}(s x)=B_g(x)$. Let $m_g$ and $c_g$ denote
the order and leading coefficient of $a_g$ in the tame coordinates.

`cyclic_product` chooses representatives of the right cosets of
$\langle h\rangle$ with $1$ representing the subgroup itself. It reindexes
the product using the bijection from the subgroup times the representatives
to $G$. The terms in each coset run through $h^{-i}g$ for $0\le i<n$.
Iterating [`tame_rotation`](TameLeadingProof.md) gives order $m_g$ and
leading coefficient $\zeta^{-i m_g}c_g$ on that sheet. The exponent is
$B_g(s^i x)$, by induction using the pairing identity.

Set $S=\sum_{i=0}^{n-1}s^i$ and $W=-\sum_{i=0}^{n-1}i s^i$, the operators
`cyclicSum` and `cyclicWeight`. Multiplying the powers, `orbit_terms`
gives the following order and leading coefficient for the coset product.

$$
 m_g B_g(Sx),\qquad \zeta^{m_g B_g(Wx)} c_g^{B_g(Sx)}.
$$

The proof applies `cyclic_product` separately to the two invariants.
Outside the distinguished coset, $m_g=0$, so the order is zero for all
$x$. On $\ker S$ the factor involving $c_g$ is also trivial in every
coset. Hence the leading coefficient on that kernel is $1$ for every
other coset. Since $m_1=1$, the total order is $B_1(Sx)$ and the total
leading coefficient on $\ker S$ is $\zeta^{B_1(Wx)}$. These are exactly
the two tests for the product to represent $B_1$.
