# Volume and energy of shifted tests

This module gives an analytic estimate for the shifts used in the strip
criterion of `ShiftOperators`, motivated by Arthur, *A stable trace formula
III*, §4, pp. 44–46, Lemma 4.1.

Let $H$ be a Hausdorff topological group with a left-invariant Borel
measure $m$ finite on compact sets. Suppose $K$ is compact with nonempty
interior. Cover $K K$ by $A$ left translates of $K$. Multiplying the
cover on the right by $K^n L$ and using left invariance gives by induction
$$m(K^{n+1}L)\le m(KL)A^n$$
for every compact $L$. In particular $A$ is independent of $L$.

Fix a direction $v$, an isometric action of a finite group $W$ and a strip
width $r$. `EnergyBound` requires a finite measure $\nu$ on the space of
continuous real-linear functionals with complex values. Almost everywhere
$\|\operatorname{Re} z\|\le r$, and the sequence $f_n$ satisfies
$$\int_H |f_n|^2\,dm \le \int \left|\sum_{w\in W}\exp(z(wv))^n\right|^2 d\nu(z).$$
The right side is bounded by $\nu(1)|W|^2\exp(2r\|v\|)^n$, where $\nu(1)$
is the total mass. This hypothesis allows for spectral weights from the
original test and a fixed smoothing factor. The module does not establish
a Plancherel formula.

For continuous $f_n$ supported in $K^{n+1}L$, `integral_norm_rate` integrates
$u\le 1+u^2$ on that compact set. The two bounds yield
$\int_H |f_n|\,dm\le C R^n$ with $R=\max(A,\exp(2r\|v\|))$ independent of
$L$, $f$ and $\nu$.
