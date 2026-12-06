# The relative logarithm in the Harris compact picture

Write \(v_0\) for the standard isotropic column at the distinguished place,
\(M(g)\) for the matrix there, and \(\nu(g)\) for the multiplier. The logarithm
on the line stabilizer from `HarrisRankOneInductionTwist` extends to the whole
real matrix group by
\[
L(g)=\log\|v_0\|_2-\log\|M(g^{-1})v_0\|_2-\tfrac12\log|\nu(g)|.
\]
The inverse column is nonzero by invertibility, so \(L\) is continuous.
For \(p\) in the line stabilizer, the identity
\(M((pg)^{-1})v_0=a(p)^{-1}M(g^{-1})v_0\) gives
\(L(pg)=\ell(p)+L(g)\). For \(k\) in the compact part,
\(M(k^{-1})\) is unitary for the Euclidean norm and \(\nu(k)=1\), giving
\(L(gk)=L(g)\). The proof of norm preservation uses the Euclidean inner
product and the ordinary unitary identity in the distinguished factor.

The function \(c(x,g)=L(xg)-L(x)\) is a continuous additive cocycle for
right translation. Left multiplication of \(x\) by a line stabilizer
element does not change it, since the two logarithms acquire the same
summand. At \(x\) in the compact part it is \(L(xg)\), since \(L(1)=0\).
In the compact picture for basic induction, multiplying this real
cocycle by the complex parameter and exponentiating gives the relative
character factor.

`harrisRankOneCompactWeightProperties` proves the continuity and
covariance properties and the two cocycle identities packaged in
`HarrisRankOneCompactWeightStatement`.

[Clozel–Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie réductifs. II*, §2.1](https://numdam.org/articles/10.24033/asens.1602/)
