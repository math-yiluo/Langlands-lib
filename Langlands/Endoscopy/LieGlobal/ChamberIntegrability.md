# Integrability from simple-root coverage

`ChamberIntegrabilityStatement` gives the analytic implication of
Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.8,
pp. 220–223. It uses the shape of the representatives on p. 221 and the
support condition (2) on p. 222. The two integrands occur in §§10.8–10.9.

Let $G$ be connected reductive over a number field $k$, with finite Lie
coordinates, and let $f$ be Schwartz–Bruhat in these coordinates. Take
a finite set $\Delta$ of simple directions and nonnegative integer
coefficients $m_{i\alpha}$ for each coordinate $i$. Write
$r_i(h)=\sum_{\alpha\in\Delta}m_{i\alpha}h_\alpha$ for `rootLog` with
the $i$th coefficient tuple.

`HasRootChamberCover` requires a constant $B\ge 0$ and a compact set
$Q\subseteq\mathrm{GL}_n(\mathbb A_k)$ with the following property.
Each class in $G(k)\backslash G(\mathbb A_k)^1$ has a representative $g$
and parameters $h,x,q$ such that

* $h_\alpha\ge -B$ for every $\alpha$ and $x_i=\pm r_i(h)$ for every $i$.
* In row coordinates $\operatorname{Ad}(g^{-1})$ acts by the diagonal
  with entries $e^{x_i}$ at infinity and the identity at finite places,
  followed by right multiplication by $q\in Q$.
* If $f(\operatorname{Ad}(g^{-1})X)\ne 0$ for rational $X$, then for
  each $\alpha$ some $i$ has $X_i\ne 0$, $m_{i\alpha}>0$ and $x_i=r_i(h)$.

The last condition models the negative root components under the inverse
torus action. The zero weight can be represented by a row of zeros.
The construction of this cover for elliptic support is separate.

Under these hypotheses the sum `lieThetaAbs` is uniformly bounded on the
quotient, and both `lieThetaAbs` and `lieTheta` are integrable for
`normOneRationalQuotientHaarMeasure`.
