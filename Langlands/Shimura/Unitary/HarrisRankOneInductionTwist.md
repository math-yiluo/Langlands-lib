# Relative characters of the Harris isotropic-line stabilizer

Let \(P\) be the stabilizer of the standard isotropic line at the distinguished
place of signature \((r,1)\), with \(r>0\). Its character \(a(p)\) is the
scalar by which \(p\) acts on the isotropic column \(v_0\) whose last coordinate
is one. With \(\nu\) the similitude multiplier, define
\[
\ell(p)=\log |a(p)|-\tfrac12\log|\nu(p)|,\qquad
\xi_s(p)=\exp(s\ell(p)) \quad (s\in\mathbb C).
\]
The normalization uses the absolute multiplier, so the formula is defined for
both signs. It gives a relative character for the continuous parameter in
rank-one parabolic induction, the parameter appearing in the basic induction
construction of Clozel–Delorme, §2.1, printed p. 198.

The proof cuts out \(P\) by the closed equation \(p v_0=(p v_0)_{\mathrm{last}}v_0\)
in the continuous matrix chart. Invertibility gives \(a(p)\ne0\), and composition
of the line actions gives multiplicativity. The logarithm identities make
\(\ell\) additive, so the exponential is a character. For \(p\) in the compact
intersection, all powers of \(|a(p)|\) lie in the compact image of the compact
part under the absolute last-coordinate function. Boundedness in both directions
gives \(|a(p)|=1\), and \(\nu(p)=1\) there. Entire dependence follows from that of
the complex exponential, and for purely imaginary \(s\) its exponent is purely
imaginary.

`HarrisRankOneInductionTwistStatement` states closedness of \(P\), continuity in
\(p\) for each parameter, entire dependence on \(s\) for each \(p\), triviality
on the compact intersection, and modulus one at imaginary parameters.
`harrisRankOneInductionTwistProperties` proves this statement.

[Clozel–Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie réductifs. II*](https://numdam.org/articles/10.24033/asens.1602/)
