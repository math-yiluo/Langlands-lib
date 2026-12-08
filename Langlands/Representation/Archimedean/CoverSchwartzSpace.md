# Schwartz functions on finite central covers

`CoverSchwartzSpace` is the complex vector space of Schwartz densities \(f\,d\mu\) used
in Bernstein–Krötz, §2.5. Here \(\mu\) is the Haar measure used in the integrated
action. `coverAlgebraicScale` pulls back the algebraic scale along the projection to
the linear group. It uses the maximum of \(1\), the norm of the matrix representing
\(g\), and the norm of its inverse, with norms in the ambient finite-dimensional
algebra. Passing from this representative to the sum of squares in §2.1.2 leaves
the scale class unchanged.

The regular action has value \(f(x^{-1}gy)\) at \(g\). Taking all words of right
derivatives of \((x,y)\mapsto f(x^{-1}y)\) along the lifted one-parameter subgroups
in the two factors, then evaluating at \((1,g)\), gives the mixed derivatives
\(L_uR_v f(g)\) of §2.5. Membership requires continuous derivatives of every order
and integrability of each derivative after multiplication by each nonnegative
integral power of the scale. The topology is determined by the maps sending a
function to these weighted derivatives in \(L^1(G,\mu)\).

Joseph Bernstein and Bernhard Krötz, *Smooth Fréchet globalizations of
Harish-Chandra modules*, Israel J. Math. 199 (2014), 45–111. See pp. 5–6 and
11–12 of [arXiv:0812.1684v3](https://arxiv.org/abs/0812.1684v3).
