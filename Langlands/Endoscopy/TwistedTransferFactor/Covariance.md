# Relative tests for the character laws

`CovarianceStatement` reduces covariance of an absolute factor to `RatioLaw` on matching pairs. It applies both to the extension by zero before the discriminant and to the full raw factor on regular points. For the latter, a pointwise criterion also allows geometric source conjugacy with no rational conjugator.

## The comparison on matches

Take the local hypotheses and notation of [Raw](Raw.md). Fix either corrected convention $n$, and let $r_n(z,y)$ be the [relative product](Absolute.md) of the first three terms in this convention. For $y=(\gamma_1,p)$ and $z=(\gamma'_1,q)$ consider
$$
\gamma'_1\sim_{\mathrm{geom}}c\gamma_1,\qquad q=x^{-1}p\alpha(x)
$$
with $c$ in the rational auxiliary kernel and $x\in G(F)$. Here $\sim_{\mathrm{geom}}$ uses the auxiliary twist. For a function $m(c,x)$ with values in $\mathbb C^\times$, `RatioLaw` requires $r_n(z,y)=m(c,x)$ whenever both pairs match.

For $b$ satisfying `IsAbsolute`, [Transfer.FactorLaw](../Transfer/Conventions.md) for the given orbital integral data $D,S$ is equivalent to `RatioLaw` with $m(c,x)=S.\chi(c)^{-1}D.\omega(x)$. This part uses the affine hypotheses on $G,H,J$ needed for those data. For $\Delta$ satisfying `IsRaw`, `RawLaw` requires $\Delta(z)=m(c,x)\Delta(y)$ for all such pairs with regular entries. It too is equivalent to `RatioLaw`, for every $m$.

## Geometric conjugacy

Keep the auxiliary condition and allow $p,q$ to be geometrically twisted conjugate regular points. For any $a\in\mathbb C^\times$, the identity $\Delta(z)=a\Delta(y)$ holds precisely when $r_n(z,y)=a$ whenever both pairs match. The conditional test makes sense even away from the support. It uses [invariance of the fourth term](Discriminant.md). These equivalences do not evaluate the third term or identify the multiplier from cohomology.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §5.1 pp. 51–52 and 55 for the definition by ratios, Lemmas 5.1.B–C and the changes of arguments of Theorem 5.1.D.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 pp. 13–14 for the corrected relative products and character conventions.
