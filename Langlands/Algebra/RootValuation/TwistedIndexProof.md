# The index of the twisted Cartan lattice

`Langlands.RootValuation.twistedIndex` proves `TwistedIndexStatement` from
[`TwistedBasis`](TwistedBasis.md). For the shifts $s_i$ of any supplied twisted
basis and a periodic integral matrix realizing $w$ in a possibly different
basis, it gives
\[
  2\sum_i s_i = \ell\,\operatorname{conductor}(w)
               = \ell\bigl(\dim_k V - \dim_k V^w\bigr).
\]

## The integral comparison

For the integer matrix $M$ with $M^\ell=I$, form
\[
  G = \sum_{j=0}^{\ell-1} (M^j)^T M^j.
\]
The term at zero is the identity and every other term is positive
semidefinite. Thus $G$ is positive definite and has nonzero determinant.
Increasing $j$ by one replaces the initial identity by the same term at
$\ell$, so $M^TGM=G$. The relation $M^TG=GM^{\ell-1}$ now yields equality
of characteristic polynomials by `Matrix.charpoly_eq_of_mul_eq_mul` and
invariance under transpose.

This comparison takes place over $\mathbb Z$. Mapping the polynomial
identity to $k$ preserves it even if the determinant of $G$ becomes zero.
In the given ordinary basis the image of $M^{\ell-1}$ is the matrix of
$w^{-1}$ by uniqueness of inverses. Consequently $w$ and $w^{-1}$ have
the same characteristic polynomial over $k$.

## Counting the shifts

Let $t_i$ be zero for $s_i=0$ and $\ell-s_i$ otherwise. In the twisted
basis $b_i$, the relation $\zeta^{s_i}w b_i=b_i$ gives diagonal entries
$\zeta^{t_i}$ for $w$ and $\zeta^{s_i}$ for $w^{-1}$. Taking the multiset
of roots of each characteristic polynomial keeps all multiplicities.
Primitivity makes $j\mapsto\zeta^j$ injective on `Fin ℓ`, so the multisets
of the $s_i$ and $t_i$ coincide.

It follows that twice the shift sum is $\sum_i(s_i+t_i)$. Each term is
$\ell$ precisely when $\zeta^{t_i}\ne 1$, and zero otherwise. The number
of these nonzero terms is the rank of the diagonal matrix of $w-I$.
Its kernel is `weightSpace w 1 0`, so rank-nullity identifies this rank
with `conductor w`.

## Relation to the lattice formula

In Goresky, Kottwitz and MacPherson, *Codimensions of root valuation
strata*, §4.3, (4.3.1), p. 7, the eigenspace of eigenvalue $\zeta^{-j}$
occurs with the factor $\epsilon_E^j$. The sum of the corresponding
exponents is the numerical lattice term in the proof of Lemma 8.2.1,
(8.2.2), p. 18. The Lean result establishes this numerical identity given
the twisted basis and the integral realization. The construction of the
lattice quotient and the other term in the Jacobian valuation lie outside
this result.

The cited edition is `gkm-root-valuation-strata-math-0601197v1`, arXiv
math/0601197v1, PDF SHA-256
`6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`.
