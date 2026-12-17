# Corrected power pullback at infinity

`KPArchRegularLiftStatement` concerns a number field, a positive covering degree with a primitive root in the field, and a rank-two trace cover of twist zero. Given a continuous compactly supported function $b$ on the pure archimedean covering group, define

$$
f(g)=\frac{W(g^n)}{W(g)} b(g^*).
$$

Here $W$ is the product of the square roots of the absolute Weyl discriminants over all infinite places, with the complex norm squared before taking the square root. Division at zero uses Lean's convention. The lift $g^*$ combines local power lifts by `kpArchAssembly`. For even degree and nonzero local trace, `kpArchRootSign` uses the quadratic symbol of the negative determinant and the trace, mapped into the roots of unity. The sign is one in all other cases.

The projection of $g^*$ is $g^n$. If the projection of the closed support of $b$ is regular semisimple in every coordinate, $f$ has compact support. Under that condition, local agreement with smooth functions at all roots of the projected closed support suffices to realize $f$ as an ordinary smooth compact kernel.

For each rational $x$ with regular semisimple $x^n$, the statement gives a `kpTraceStarFamily` such that on the product of the centralizer quotients, the value of $f$ on the linear orbit times the infinite Weyl factor for $x$ equals the value of $b$ on the joint star orbit times the factor for $x^n$. Both functions on the quotient product are integrable for any Borel measure finite on compact sets, and the same weighted identity holds for their integrals. This part requires no regularity of the projected support or spherical invariance.

This is an internal construction. It extends `kpRankTwoTraceSigns` to local inputs and uses the conjugated-root description of `starOrbit` in `KPArchRegularOrbit`. The Weyl ratio is chosen to give the weights of `KPArchJointMatch` on each such orbit. The statement leaves smoothness at roots as a hypothesis and makes no assertion of transfer at singular orbits.
