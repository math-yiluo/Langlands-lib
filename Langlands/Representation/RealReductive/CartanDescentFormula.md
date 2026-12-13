# Descent of quotient integrals

Let $H,L$ be closed subgroups of a second countable locally compact group $G$, with $H$ abelian, and let $U=H\cap L$ be cocompact in $H$. Use the given quotient formula for $H\backslash G$ and two-sided Haar measure on $L$. This module derives the integration identity needed for Cartan descent from `CartanDescentAveraging` and the Weil formula in `QuotientMeasureExistence`.

Fix Haar measure on $U$. Choose a continuous compactly supported nonnegative weight $\theta$ on $H$ with $U$-average one everywhere, using compact representatives. Its integral $c$ over $H$ is strictly positive. If a compact test $\rho$ on $G$ has $U$-average one along $Hx$, then its $H$-average at $x$ is $c$. Indeed the two formulas for the integrated correlation on $U\times H$, applied to $\theta$ and $h\mapsto\rho(hx)$, give the two sides.

For continuous left $H$-invariant $P$ with compact representatives for its nonzero set modulo $H$, take a compact weight $\rho$ whose $U$-average is one wherever $P$ is nonzero. Compact representatives modulo $U$ are obtained by multiplying the two sets of representatives. Write $F=\rho P$. Its $U$-average is $P$ and its $H$-average is $cP$.

Let $w$ be continuous with compact support and $L$-average one wherever $P$ is nonzero. The correlation
$$g(l)=\int_G w(x)F(lx)\,dx$$
is a continuous compact test on $L$. Fubini gives its $U$-average as $\int_G w(x)P(lx)\,dx$. Its integral over $L$ equals the integral of $F$ over $G$ by the second correlation formula. Applying the two Weil formulas therefore gives
$$\int_{U\backslash L}\int_G w(x)P(lx)\,dx\,d\eta_0(l)=c\int_{H\backslash G}P(x)\,d\nu(x).$$
Here $\eta_0$ is compatible with the fixed Haar measures on $L$ and $U$. Rescaling it by $1/c$ gives the required nonzero right-invariant measure, finite on compact sets and independent of $P$ and $w$.
