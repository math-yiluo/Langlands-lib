# Continuity and covariance of the split archimedean integral

For the archimedean reduction in AGIKMS v3, §2.6, pp. 52–53, take the
pinned split integral of §2.7, Proposition 2.7.3. Write $q(z)$ for the
open chart and $Jf(g)=\int f(q(z)g)\,dz$ for `SL2.intertwine` with the
specified additive Haar measure.

Let $d$ be the real dimension of the field. If $f$ is continuous with
`Split.UpperNorm a f` and $a>d$, `UpperNorm.intertwine_integrable` proves
integrability for every $g$ by applying the chart estimate to the right
translate of $f$. `UpperNorm.continuous_intertwine` proves continuity of
$Jf$. For $g$ in a compact neighborhood of a point, bound $f(q(z)g)$ for
$\|z\|\le 1$ and $f(\bar n(z^{-1})g)$ for $\|z\|\ge 1$ by a common
constant $C$. Both sets of arguments lie in the product of the compact
images of the closed unit ball (taken in union) with that neighborhood.
The triangular factorization gives the integrable majorant
$C\max(1,\|z\|)^{-a}$ in `UpperNorm.compact_bound`, so dominated
convergence applies.

`UpperLaw.intertwine` gives the exact covariance with character
$\chi^{-1}$ and parameter $-s$ when the absolute real determinant of
multiplication by $x$ is $\|x\|^m$. The chart identity for multiplication
on the right by $\mathrm{diag}(x,x^{-1})n(y)$ moves the diagonal to the
left with $x$ inverted and replaces $z$ by $x^{-2}z+y$. The Jacobian
formula and translation invariance give the factor $\|x\|^{2m}$, which
changes $-m(s+1)$ to $m(1-s)$. The change of variables holds for the
Bochner integral with its usual zero convention outside integrability.
The convergence condition above gives the ordinary absolutely convergent
interpretation.

`Split.ReflectedSection` groups absolute convergence at each group
element, continuity, and the reflected law. `UpperLaw.reflectedSection`
combines the three proofs under the source law, determinant formula,
continuity, and norm exponent bound above.
