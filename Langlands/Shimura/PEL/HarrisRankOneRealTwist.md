# The rank-one relative twist on the Harris real points

Let \(G\) be the real scalar-extension group of the Harris similitude datum of
rank \(r+1\), where \(r>0\). Let \(P\) be the inverse image of the stabilizer
of the distinguished isotropic line under the real matrix chart. Let \(K_0\)
be the multiplier-one part of the centralizer of the Harris homomorphism.
The continuous chart shows that \(P\) is closed. It takes \(K_0\) to the
compact part of the matrix group. Applying the matrix factorization to the
inverse of a group element gives \(G=PK_0\).

Write \(a(p)\) for the action of \(p\in P\) on the distinguished line and
\(\nu\) for the multiplier. The relative logarithm and the complex parameter
give the character
\[
  \ell(p)=\log|a(p)|-\tfrac12\log|\nu(p)|,\qquad
  \chi_s(p)=\exp(s\ell(p)).
\]
The chart identifies the line and multiplier coordinates with those used in
`HarrisRankOneInductionTwist`. Thus \(\chi_s\) is continuous in \(p\), entire
in \(s\) at each \(p\), trivial on \(P\cap K_0\), and of modulus one for
imaginary \(s\).

A central point gives a matrix at the distinguished place that commutes with
every matrix there. Taking constant coordinate families in the real matrix
algebra proves this from `realElement_commute_of_mem_center`. Such a matrix
is scalar, so the point lies in \(P\). The similitude relation for a scalar
\(a\) gives \(\nu=|a|^2\), which makes \(\ell\) vanish on the centre.

The Euclidean norm formula of `HarrisRankOneCompactWeight` pulls back to
`harrisRealRankOneLogWeight`. For an isotropic column \(v\) in the matrix
chart its formula is
\[
  L(g)=\log\|v\|-\log\|g^{-1}v\|-\tfrac12\log|\nu(g)|.
\]
It satisfies \(L(pg)=\ell(p)+L(g)\) and \(L(gk)=L(g)\) for \(p\in P\)
and \(k\in K_0\). Its difference \(c(x,g)=L(xg)-L(x)\) is continuous and
satisfies \(c(x,gh)=c(x,g)+c(xg,h)\) and \(c(px,g)=c(x,g)\).
The chart and the formulas apply to either sign of the multiplier.

`HarrisRankOneRealTwistStatement` collects these properties, and
`harrisRankOneRealTwistProperties` proves them. This is the relative character
and right-translation weight for the rank-one instance of the complex induction
parameter in §2.1 of Clozel–Delorme. [Clozel–Delorme, *Le théorème de
Paley-Wiener invariant pour les groupes de Lie réductifs. II*](https://numdam.org/articles/10.24033/asens.1602/).
