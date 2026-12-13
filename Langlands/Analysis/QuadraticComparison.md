# Comparison of quadratic integrals through approximation

For an additive Haar measure $\mu$ and a symmetric real form $B$ on a finite-dimensional real normed space $E$, write
$$I(a,s)=\int_E e^{iB(x,x)/s^2} a(x)\,d\mu(x).$$
This is `quadraticIntegral`. The normalization `quadraticNormalize d` multiplies by $s^{-d}$. For $s>0$ the change of variables $x=sy$ converts $s^{-n-\dim E}I(a,s)$ into the integral with phase $B(y,y)$ and amplitude $a(sy)$, multiplied by $s^{-n}$.

`IsQuadraticError r D` represents a sequence $D_k$ on positive scales by such integrals on an $r$-dimensional space. Its form and conull open domain satisfy the hypotheses in [DilationDifference](DilationDifference.md). The amplitudes are smooth on that domain, vanish outside a fixed open ball and tend uniformly to zero with every finite set of initial derivatives on the domain. The representation may use a different space of the same universe as the ambient one.

`HasQuadraticComparison μ B r z F` requires smooth compactly supported amplitudes $a_k$ on $E$ with $a_k(0)\to z$ and a decomposition of $I(a_k,s)-F(s)$ for all positive scales into a fixed finite sum of these errors. The definition is motivated by applying integration over Cartan subalgebras to compact approximations of a Schwartz function. In this application the smaller spaces would have Cartan dimension and the errors would come from orbital integrals of the approximation remainders.

## Conditional comparison theorem

Assume `QuadraticStationaryPhaseStatement` and `QuadraticDilationEstimateStatement`. For nondegenerate $B$, `quadraticComparison_limit` gives a nonzero constant $c$ depending only on the ambient phase and measure. If the comparison holds and $n+r=\dim E$, then
$$D_n\big(s\mapsto s^{-n-r} F(s)\big)(t)\longrightarrow cz\qquad(t\downarrow 0),$$
with $D_n$ the normalized dilation difference.

For fixed $k$, the change of variables on the ambient space and stationary phase give the limit $ca_k(0)$, preserved by $D_n$. On each error space that change of variables leaves the extra factor $s^{-n}$. The dilation estimate bounds the resulting difference by a fixed constant times finitely many uniform derivative bounds. This gives convergence to zero uniformly on $0<t\le1$, encoded as convergence along the product of the sequence filter and the principal filter of that interval. Taking the finite sum and using linearity gives uniform control of the discrepancy. For a prescribed tolerance, choose $k$ first to control the discrepancy and the distance from $ca_k(0)$ to $cz$, then take $t$ small enough for the fixed compact amplitude.
