# Regular parabolic descent with a compact coefficient

`ParabolicDescentStatement` deduces a change of weighted orbital integrals
from `ParabolicDisplacementStatement` and `LieTrace.ParabolicTestStatement`.
Let $F$ be a nonarchimedean local field of characteristic zero. Use untwisted
`LeviCoordinates` for a rational parabolic of a connected reductive $G$ over
$F$, with Levi $L$, unipotent radical $U$, and compact subgroup $K$.
The affine groups are of finite type. Denote both the Levi inclusion and
its differential by $i$.

Choose a single additive Haar measure $dN$ on $\mathfrak u$ matching the
chart measure $du$ in the sense of `LieParabolic.Matches`. Given any family
of locally constant functions $w_x$ on $K$, there are linear maps $T_x$
from Schwartz–Bruhat tests on $\mathfrak g$ to those on $\mathfrak l$ with
absolutely convergent formula
$$
 (T_x f)(Y)=\int_{K\times\mathfrak u}
     f(\operatorname{Ad}(k^{-1})(iY+N))\,w_x(k)\,dk\,dN .
$$
The family satisfies `IsParabolicTransform` and `UniformTestPeriods`. For a
fixed open additive subgroup of periods of the input tests, a common open
subgroup of periods works on the target for every parameter $x$.

Take $z$ regular in $L$ with $iz$ regular in $G$. In both groups this means
nonzero Lie discriminant and a maximal torus representing the full element
centralizer. Write $A$ and $B$ for the respective rational stabilizers.
Assume $dg$ is the pushforward of $dl\,du\,dk$ by $(l,u,k)\mapsto i(l)uk$,
and the inclusion gives a topological group isomorphism $A\simeq B$
preserving their Haar measures. Use the compatible left quotient measures.
If $v$ on $B\backslash G(F)$ and $b$ on $A\backslash L(F)$ satisfy
$v([i(l)uk])=b([l])w_x(k)$, `LieParabolic.Descends` gives
$$
 |D_G(iz)|^{1/2}\int_{B\backslash G(F)}
       f(\operatorname{Ad}(g^{-1})iz)v([g])\,d[g]
 =
 |D_L(z)|^{1/2}\int_{A\backslash L(F)}
       (T_x f)(\operatorname{Ad}(l^{-1})z)b([l])\,d[l] .
$$
Absolute integrability of the left integrand is assumed and that of the
right integrand is a conclusion. The absolute value is residue-normalized.

This is a derived form of the regular calculation in J.-L. Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques* (1995),
III.3(d), pp. 49–50, with a compact factor as in the test for (f), p. 50.
The weight factorization is an explicit hypothesis, allowing a constant
compact factor as well. `SimultaneousTransfer.ParabolicChart.quotientMeasure`
gives the quotient change of variables. Fubini and the displacement measure
identity then supply the ratio of discriminant square roots, leaving precisely
the test integral above. No comparison with a separately fixed exponential
measure or extension to singular points is asserted here.
