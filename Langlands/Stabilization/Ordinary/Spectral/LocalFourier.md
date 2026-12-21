# Fourier decay on local height lattices

For the local terms in Arthur, *A stable trace formula III. Proof of the
main theorems*, §4, proof of Lemma 4.3, pp. 56–57 and 59–60, two analytic
operations are useful. One passes from a smooth tempered transform to
height coefficients. The other sums transferred coefficients on possibly
different height lattices. Compare Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VIII.1.7, p. 951, (3)–(4),
VIII.1.8, p. 952, and the elliptic case of VIII.3.6, pp. 965–966.

Let $L$ be an integer submodule of a normed additive group $E$, with
finite integral basis $b$ indexed by $J$. Write $n=b^{-1}X$ for the
coordinate vector of $X\in L$. With $\mu$ a finite invariant measure
on the product of circles, `heightCoeff` is
$$
c(X)=\int_{(S^1)^J} f(z)\prod_{j\in J}z_j^{-n_j}\,d\mu(z).
$$
The usual inversion normalization is Haar probability. Decay holds for
any finite Haar normalization. The minus sign agrees with the
$e^{-\langle\lambda,X\rangle}$ of VIII.1.7.

`rapid_heightCoeff` assumes that the lift of $f$ to real angles is
smooth. For each $k$, bound $f$ and its $k$th derivatives in each
coordinate by a common constant $M$ using compactness. The estimate
`one_add_norm_pow_mul_norm_torusFourierCoeff_le` in
`Langlands.HarmonicAnalysis.TorusFourierDecay` gives
$$
(1+\|n\|_\infty)^k |c(X)|
   \le 2^k(1+|J|)M\mu((S^1)^J).
$$
Expanding $X$ in the basis and using the triangle inequality gives
$1+\|X\|\le (1+\|n\|_\infty)(1+\sum_j\|b_j\|)$, so `Rapid c` holds in
the ambient norm. This proof also covers the empty basis.

In a common ambient space, `changeHeightLattice L a` takes coefficients
on $R$, extends them by zero and restricts them to $L$. At a point of
$L\cap R$ both norms are the same. Elsewhere the new coefficient is zero.
Thus `Rapid.change` applies without a containment assumption.
`rapid_transfer` uses `Rapid.sum` to deduce rapid decay of
$$
 X\longmapsto\sum_{i\in s,\ X\in R_i}c_i\,a_i(X)
$$
for a finite set $s$ and rapid $a_i$ on $R_i$.

The argument uses the torus estimate and norm inequalities alone.
Smoothness of a particular weighted character and its identification
with the transform at hand, the elliptic transfer identity on height
fibres and the identification of the ambient height spaces must be
established in applications. No weighted character comparison or
stabilization theorem is used here.
