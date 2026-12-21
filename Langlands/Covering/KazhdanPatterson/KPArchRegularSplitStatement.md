# Positive scalar averages of a regular power pullback

`KPArchRegularSplitStatement` concerns the twist-zero rank-two cover over a number field containing a primitive root of unity of the positive covering degree $n$. Let $p$ be the pure archimedean projection and let $z$ be a continuous homomorphic lift of the positive split scalar section. For $g$ whose $n$-th power is regular semisimple at every infinite place, the assertion is

$$
  (p(z(t)) g)^* = z(t^n) g^*.
$$

Here the star denotes `kpArchCorrectedPower`. Consequently the pullback `kpArchRegularPullback` at the dilated input equals the original pullback with the covering test translated by $z(t^n)$.

For a rational $x$ with regular semisimple $x^n$, one star family works for every tuple of archimedean centralizer cosets $q$, every function $b$ on the pure cover and every measure on the positive parameter group. The split integral of the ordinary pullback on the orbit of $x$, multiplied by the product of the archimedean Weyl factors of $x$, equals

$$
  w(x^n)\int b(z(t^n)\,\mathrm{jointStarOrbit}(x,a,q))\,d\alpha(t).
$$

The equality uses Lean's total Bochner integral and makes no integrability assertion. There is no change of integration variable or spherical invariance hypothesis.

This internal result combines uniqueness of continuous lifts on the connected scalar group with scalar invariance of the Weyl discriminant and the orbit computations of `KPArchRegularLiftProof`. It connects the regular power pullback to the averaging convention of `KPJointSplitAverage`.
