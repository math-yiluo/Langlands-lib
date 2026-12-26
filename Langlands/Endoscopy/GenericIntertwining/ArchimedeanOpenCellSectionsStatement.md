# Smooth induced sections supported in the open cell

`OpenCellJacquetSections` states the existence of the smooth induced sections that Wallach, *Real Reductive Groups II*, builds in the proof of Theorem 15.6.7, p. 400, from a compactly supported function on the unipotent radical. This module states the result and does not prove it.

## Data and hypotheses

The data are a minimal parabolic pair `B`, a parabolic pair `P`, a Jacquet cell `c` with Whittaker subgroup `U`, a character `χ` of `U` and a Hilbert representation `σ` of the zero Levi subgroup of `P`. The only hypothesis is `GenericCell B P c χ`. The pair `P` need not be minimal or cuspidal, and nothing is assumed of `σ`.

## Conclusion

There is a function $\varphi$ on `c.domain` such that:

- $\varphi$ is continuous and has compact support;
- $\displaystyle\int \varphi(n)\,\chi(n)^{-1}\,d\mu(n)=1$, where $\mu$ is `c.μ` and $\chi(n)$ means $\chi$ of the image of $n$ in `U`;
- for every complex exponent $x$ of `P` and every smooth vector $v$ of `σ` (an element of `smoothVectorsFrechet P.zeroLevi σ.toFrechet`), there is a smooth section $F$ in `P.normalizedInductionSmooth σ x` with
$$
F(n^{-1}k)=\varphi(n)\,v\qquad\text{for all } n\in\texttt{c.domain},\quad k=\texttt{c.long}.
$$

The function $\varphi$ does not depend on $x$ or $v$.

## Relation to the source

In Wallach's notation let $P$ be the standard parabolic with radical $N$. In the proof of Theorem 15.6.7, pp. 399–400, the auxiliary inducing representation is $\eta$ in the middle term of the exact sequence. Wallach chooses $\varphi\in C_c^\infty(N)$ with $\int_N\chi(n)^{-1}\varphi(n)\,dn=1$. For $v\in H_\eta^\infty$ he defines a section of $I^\infty_{\bar P,\eta,\nu}$ on $\bar P N$ by the value $\varphi(n)v$ at $n\in N$ and left covariance under $\bar P$. He extends it by zero off $\bar P N$. Compact support in the open chart makes this extension smooth. For a minimal pair with irreducible finite-dimensional unitary inducing representation $\xi$, this support condition places the compact-picture vector in $U_{\xi,\nu}$ of Theorem 15.6.1, p. 394.

In the right covariant conventions of `ArchimedeanCuspidalStatement`, Lean's `P` corresponds to Wallach's $\bar P$ and `σ` plays the role of $\eta$. For $k=\texttt{c.long}$ and $n=k n_0 k^{-1}$, the point $n^{-1}k=k n_0^{-1}$ corresponds to $n_0\in N$. The construction works for an arbitrary inducing Hilbert representation because smoothness along the Levi only requires smoothness of the orbit map $m\mapsto\sigma(m)^{-1}v$. Transporting the bump and normalizing with respect to `c.μ` gives the required values on `c.domain`. The statement asks only for continuity and compact support of the bump and prescribes the values of the smooth section on these representatives.
