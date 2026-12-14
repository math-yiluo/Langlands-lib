# Realizing full central averages

Let $G$ be a second countable locally compact Hausdorff group with its Borel structure and let $Z$ be its centre. Given a character $\omega: Z\to\mathbb C^\times$, `IsKPFullTest` asks that $F:G\to\mathbb C$ be continuous, satisfy
$$F(zg)=\omega(z)^{-1} F(g),$$
and vanish off $ZS$ for some compact $S\subset G$. This is a sufficient condition for realizing a prescribed function in the full average used in `KPTraceGeometricComparison`.

For any Haar measure on $Z$ and any homomorphism $i:A\to Z$ from a finite abelian group, `IsKPFullTest.representative` constructs a continuous $i(A)$-invariant weight $b$ with $bF$ compactly supported and
$$\int_Z b(zg) F(zg)\omega(z)\,dz=F(g).$$
The construction uses `exists_continuous_isNormalizingFunction` from `Langlands.Analysis.Local.QuotientNormalizingFunction`. The centre is closed and its Haar measure is right invariant by commutativity. Take the normalizing function $\rho$ there and average $\rho(i(a)g)$ over $a\in A$. Translation permutes the terms, and each summand integrates to one on every central orbit. Where $bF$ is nonzero, some translate by $i(a)$ lies in the compact set supplied by the normalizing function for $S$. A finite union of inverse translates thus bounds the support.

Suppose further that $\Gamma$ is discrete in $G$, $\omega$ is continuous and trivial on $\Gamma\cap Z$, and every element of $Z$ can be translated by $\Gamma\cap Z$ into a fixed compact subset of $G$. Then `IsKPFullTest.realize` combines this representative with `exists_kpTraceRationalCutoff` to give a `KPTraceCentralTest` with the prescribed measure, character and full average. Its compact test vanishes wherever $F$ vanishes and retains the inverse character under $i(A)$. This last property permits imposing the coefficient character before taking the full central average.
