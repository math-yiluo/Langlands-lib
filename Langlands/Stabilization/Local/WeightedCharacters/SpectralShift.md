# Spectral shift and factorization of the normalizing ratio

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, bottom of p. 1177 and first two displays and factorization on
p. 1178, use the central twist of an unramified parameter to turn
variation of a weight factor into translation in a single complex variable.
`SpectralShiftStatement` gives this calculation and the induced factorization
of the ratio.

## Frobenius convention

Write $Z=Z(\widehat M)^{\Gamma_F,\widehat\theta}$, realized by `twistFixed R`,
and let $V=\widehat{\mathfrak g}[\alpha]$ as in `AdjointWeight`. The index
$i$ runs over places outside the omitted set. Its residue cardinality is
$N_i>1$. Write $x_i=(g_i,w_i)$ for the given Levi L-group elements. The
statement assumes that $\operatorname{Ad}(g_i)$ preserves $V$ and that
`HasPartialL` holds for the resulting polynomials and $L$.

For the spectral parameter $\lambda$ the data used are its Frobenius values
$t_i\in Z^0$ and the number $d=d\alpha(\lambda)$, with
$\alpha(t_i)=N_i^{-d}$. This sign uses Frobenius of absolute value
$N_i^{-1}$. The calculation applies to every family satisfying this
relation. It does not require constructing $\lambda$ from its values.
`shiftedFrobenius` sends $x_i$ to $y_i=(t_i g_i,w_i)$. It preserves
membership in the Levi L-group and in any endoscopic extension containing
$x_i$. The identity of Euler denominators is

$$
 \det(1-N_i^{-s}\operatorname{Ad}(t_i g_i)\mid V)
 =\det(1-N_i^{-(d+s)}\operatorname{Ad}(g_i)\mid V).
$$

Thus the translated function $s\mapsto L(d+s)$ is a continuation for the
twisted family. Every such continuation agrees with it on punctured
neighborhoods, the convention of `Global.FunctionalEquationComparison.MeromorphicEq`.

## Meromorphic ratios

In the coordinate $z=d\alpha(\lambda)$ the quotient at $s=0,1$ is

$$
 r(\alpha,c^V,\lambda)=\frac{L(z)}{L(z+1)}.
$$

`weightRatio L` is this meromorphic function of $z$. The statement asserts
`NonzeroMeromorphic` for $L$ and for the ratio. This allows zeros and poles
of finite order. A value assigned by total division at an isolated zero of
the denominator carries no assertion about the limiting value.

For an endoscopic extension containing all the $x_i$, impose the ambient
normalization, cocycle and surjectivity hypotheses of `AdjointLFactor`.
Let $S$ be the finite support of the translated centralizer summands indexed
by $Z/\ker\alpha$. In the MW setting the nontrivial weight on $Z^0$
is surjective, so every such coset has a representative in $Z^0$. If $M_q$
are continuations for these summands, then

$$
 \operatorname{weightRatio}(L)=\prod_{q\in S}\operatorname{weightRatio}(M_q)
$$

as meromorphic germs. The assumed continuations are those for the
endoscopic factors of X.4.1, p. 1177. The formula uses the same coordinate
$z$ for their corresponding weights and omits zero spaces, whose factors
are identically one.
