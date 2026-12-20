# Reading the modified weight on a regular line

`ChamberWeightStatement` formulates the polynomial step in Arthur, *The local behaviour of weighted orbital integrals*, §5, (5.5)–(5.7) and Lemma 5.4, pp. 248–249. Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195 uses the product of a root family and a height family. The resulting heights can have differences of either sign. The hypothesis here is exactly `GMFamily.IsFamily` for the exponential family, allowing these signs.

Write $n=\dim(\mathfrak a_M\cap\mathfrak a_G^\perp)$. `RayStatement` asserts existence of a regular spectral direction and convergence of the chamber sum to `twistedWeight` through the regular set. For every such direction $\Lambda$, if $H_P=z+G_P$ on chambers, its value is

$$
 \frac1{n!}\sum_P \frac{(-i\Lambda(G_P))^n}{\theta_P(i\Lambda)}.
$$

Here `theta` includes the factors of $i$ and the inverse Euclidean covolume. The shift $z$ contributes a common exponential equal to one at zero. Smooth extension gives convergence and the simple roots form a basis of the relative space, so each denominator scales by $t^n$ on the line $t\Lambda$. One way to isolate the coefficient is to take the $n$th forward difference of the numerator at $t$ with step $t$, then divide by $t^n$. For an exponential $e^{ct}$ the quotient is $e^{ct}((e^{ct}-1)/t)^n$ with limit $c^n$. On the other hand, the regular values at $t,2t,\ldots,(n+1)t$ give $n!$ times the limiting weight by the forward difference of the monomial of degree $n$. This also applies to $n=0$.

`LogStatement` specializes $G_P$ to $\sum_\omega \log(x_\omega)Y_{P,\omega}$. Distributing the power in the line formula gives a finite sum of `logWeight` products indexed by ordered $n$-tuples, with every absolute-value flag false. The coefficients are independent of $x$, the common shift and the point where the heights are evaluated. This is an algebraic identity with Lean's real logarithm. When the $x_\omega$ are norms of polynomials, their nonvanishing and the height description require separate verification.
