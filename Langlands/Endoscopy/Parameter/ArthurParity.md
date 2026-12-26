# The invariant form on the symmetric powers of the Arthur plane

The module proves that the `n`-dimensional irreducible representation $S_n=\mathrm{Sym}^{n-1}$ of $\mathrm{SL}_2(\mathbb C)$, in the monomial matrices `arthurEntry` of `arthurHom n`, has parity $(-1)^{n-1}$ for ordinary self-duality: it is orthogonal for odd $n$ and symplectic for even $n$. This is the classical fact that $\mathrm{SL}_2$ preserves the form induced by $\det(v,v')$ on $\mathrm{Sym}^{n-1}\mathbb C^2$, whose value on pure powers is $\det(v,v')^{n-1}$ (compare Fulton–Harris, *Representation Theory*, Lecture 11, on the representations of $\mathfrak{sl}_2\mathbb C$). The module proves it by direct computation.

## Statements

Write $N=n-1$, and use the basis $e_0^{N-j}e_1^j$ of `arthurEntry`.

* `purePower n p q` is the coordinate vector of $(pe_0+qe_1)^N$, with entries $\binom Nj p^{N-j}q^j$.
* `mulVec_purePower`: the matrix of `arthurHom n b` sends `purePower n p q` to the pure power of $b\cdot(p,q)$, namely of $(b_{00}p+b_{01}q,\ b_{10}p+b_{11}q)$.
* `arthurGram n` is the antidiagonal matrix with entry $(-1)^i/\binom Ni$ at $(i,N-i)$; `arthurGramInv n` is its inverse (`arthurGram_mul_inv`), and `arthurGramUnits n` is the resulting element of $\mathrm{GL}_n(\mathbb C)$.
* `purePower_gram`: on two pure powers the form is $x^{t}\,J\,y = (pq'-qp')^N$, where $J$ is `arthurGram n`.
* `eq_zero_of_purePower`: a vector orthogonal for the dot product to every `purePower n 1 t` vanishes.
* `arthurGram_invariant`: $S_n(b)^{t}\,J\,S_n(b)=J$ for every $b\in\mathrm{SL}_2(\mathbb C)$.
* `arthurGram_transpose`: $J^{t}=(-1)^N J$.
* `arthurHom_hasMatrixParity` and `arthurHom_hasParity`: `arthurHom n` satisfies `HasMatrixParity` and `HasParity` for `ConjugationData.untwisted SL₂` at the sign $(-1)^{n-1}$.

## Proof

`coeff_linear_pow` reads the coefficients of $(a+bX)^N$ off the binomial theorem. For `mulVec_purePower`, column $j$ of the matrix holds the coefficients of $(b_{00}+b_{10}X)^{N-j}(b_{01}+b_{11}X)^j$. Weighting column $j$ by $\binom Nj p^{N-j}q^j$ and summing gives, by the binomial theorem, the coefficients of $\bigl((b_{00}p+b_{01}q)+(b_{10}p+b_{11}q)X\bigr)^N$, and `coeff_linear_pow` evaluates these.

In `purePower_gram` the term of index $i$ is $\binom Ni p^{N-i}q^i\cdot\frac{(-1)^i}{\binom Ni}\cdot\binom N{N-i}p'^{\,i}q'^{\,N-i}=\binom Ni(-qp')^i(pq')^{N-i}$. The sum is $(pq'-qp')^N$ by the binomial theorem.

For `eq_zero_of_purePower`, the dot product with `purePower n 1 t` is the value at $t$ of the polynomial $\sum_i\binom Ni w_iX^i$. A complex polynomial vanishing everywhere is zero, and the binomial coefficients are nonzero.

For invariance, set $K=S_n(b)^tJS_n(b)-J$. By `mulVec_purePower` and `purePower_gram`, $\mathrm{purePower}(1,s)^t\,K\,\mathrm{purePower}(1,t)$ is the difference of
$$\bigl((b_{00}+b_{01}s)(b_{10}+b_{11}t)-(b_{10}+b_{11}s)(b_{00}+b_{01}t)\bigr)^N=\bigl(\det(b)\,(t-s)\bigr)^N$$
and $(t-s)^N$, so it vanishes since $\det b=1$. Two applications of `eq_zero_of_purePower` give first $K\,\mathrm{purePower}(1,t)=0$ for every $t$, then that every row of $K$ vanishes.

The parity identity compares $J_{i,N-i}$ with $J_{N-i,i}$. Since $\binom N{N-i}=\binom Ni$ and $(-1)^{N-i}=(-1)^N(-1)^i$, they differ by the factor $(-1)^N$. The invertible matrix $J$ therefore witnesses `HasMatrixParity`, where the conjugation is trivial and $\rho(d)=S_n(1)=1$. The Library theorem `parityMatrix` converts this to `HasParity`.
