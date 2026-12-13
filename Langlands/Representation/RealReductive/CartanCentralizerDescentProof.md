# Descent to the connected centralizer of a common Cartan element

`Langlands.RealReductive.cartanCentralizerDescent` proves `CartanCentralizerDescentStatement`. Write $G_0$ for the zero group, $s$ for the common element and $L$ for the identity component of its centralizer in $G_0$. For either Cartan subgroup $H$ put $U=H\cap L$ inside $L$. The key is to choose the measure on $U\backslash L$ before choosing the test, and then to construct the descended test using only $s$, $L$ and the common ambient data.

## The measures

By `CartanDescentPolar` the image of $s$ is normal. The connected real points hypothesis gives inner type. Thus `CartanDescentHaar` supplies right invariance of Haar measure on $L$ and compact representatives for $U\backslash H$. Fix the same Haar measure $dl$ on $L$ for both Cartans. Each $H$ is abelian. Apply `exists_descent_quotient` from `CartanDescentFormula` separately with the given compatible measures for $H\backslash G_0$. This chooses a nonzero right-invariant measure $\eta$ finite on compact subsets of $U\backslash L$, absorbing the scale from $U\backslash H$.

For regular $y\in H$ set $P_y(x)=f(x^{-1}yx)$. This function is left $H$-invariant. Its nonzero set has compact representatives modulo $H$ by the support theorem of `CartanOrbitalContinuity` applied to the singleton $\{y\}$ and the compact lifting theorem of `QuotientTopology`. For a continuous compactly supported weight $w$ with $\int_L w(lx)\,dl=1$ wherever $P_y(x)\ne 0$, the quotient formula therefore reads
$$
\int_{H\backslash G_0}P_y(x)\,d\nu(x)
=\int_{U\backslash L}\int_{G_0}w(x)P_y(lx)\,d\mu(x)\,d\eta(l).
$$

## A single test

`compact_descent_conjugators` in `CartanDescentCompact` gives a fixed compact set of representatives modulo $L$ for all $x$ with $x^{-1}yx$ in the support of $f$, whenever $y$ is sufficiently close to $s$ and commutes with it. This uses the polynomial selector of `CartanSemisimpleSelector`, compact lifting in `CartanSemisimpleOrbit` and polar decomposition of the centralizer. Normalize one weight on this compact set using `CartanDescentAveraging`.

With this weight, `CartanDescentSmooth` gives a smooth compact test $F$ on the ambient algebra such that for every sufficiently small $X$ in the zero group's Lie algebra and every $l\in L$,
$$
F(\operatorname{Ad}(l^{-1})X)=\int_{G_0}w(x)P_{s\exp X}(lx)\,d\mu(x).
$$
The uniformity in $l$ follows from the estimate in `CartanLogarithmBound`. The weight and test are common to both Cartans.

Finally include each Cartan's zero Lie algebra continuously in the zero group's Lie algebra. The Cartan exponential lies in $H$ and tends to the identity, so $y=s\exp Y$ satisfies the weight condition for all sufficiently small $Y$. At regular $y$ substitute the displayed identity into the quotient formula. The two realizations of the adjoint action agree in the ambient algebra. Evaluating at the quotient representatives used by `cartanDescentIntegral` gives precisely the two asserted eventual equalities.
