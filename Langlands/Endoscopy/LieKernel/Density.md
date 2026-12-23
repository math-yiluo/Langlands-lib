# Fourier densities of regular orbital integrals

Fix a connected reductive group over a nonarchimedean local field of characteristic zero, a unitary additive character, an invariant pairing and coherent group and centralizer measures. Use the [positive-sign Fourier transform](Comparison.md) and ambient self-dual measure $dZ$.

`DensityStatement` asserts existence of a function $d(X,Z)$ on pairs of Lie algebra points, zero if either point is outside the regular semisimple locus. It is jointly locally constant at each regular pair and invariant under independent rational conjugation of $X$ and $Z$. For each regular semisimple $X$ and every Schwartz–Bruhat test $f$ one has an absolutely convergent identity

$$
 J_G(X,\widehat f)=\int_{\mathfrak g(F)} f(Z)d(X,Z)\,dZ .
$$

Write $\delta(Z)=|D^G(Z)|_F^{1/2}$ and $\ell(Z)=\max(1,-\log |D^G(Z)|_F)$. Given compact sets $K,L$ in the Lie algebra there are $c>0$ and a nonnegative integer $n$ such that for all regular pairs in $K\times L$,

$$
 \delta(Z)|d(X,Z)|\le c\,\ell(X)^n\ell(Z)^n .
$$

The normalization of $J_G$ already includes $\delta(X)$. To pass from this ambient density to the coefficient for self-dual Cartan measures, one multiplies by $(b(Z)/a)\delta(Z)$ on regular pairs, using the [exponential scales](Analysis.md). The proposition makes no hypothesis on the coefficient function in the input data.

The source is J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.10, pp. 68–70 and VI.2–VI.3, pp. 71–72, specialized to $M=G$. The statement expresses the compact bound using one exponent, since both logarithmic factors are at least one. For the independent group and torus measures in Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–155, the quotient measure at $X$ scales the density by a positive factor constant on each rational conjugacy class of regular centralizers. Finiteness of these classes allows this factor to be absorbed in $c$.
