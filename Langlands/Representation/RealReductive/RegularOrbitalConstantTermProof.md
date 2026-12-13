# Reduction to the elliptic conjugation integral of the constant term

`regularOrbitalConstantTerm` proves `RegularOrbitalConstantTermStatement`.
The argument follows the parabolic reduction of Wallach, *Real Reductive
Groups I*, §§7.4.1 and 7.4.4, printed pp. 243–245, adapting it to the centralizer quotient and to the convention
that the nilradical variable occurs on the left in the constant term.

Conjugate $\gamma$ by $g$ so that $\delta=g\gamma g^{-1}$ has a θ-stable
fixed Cartan algebra. Conjugation identifies the centralizers and transports
the given compatible measures to compatible measures at $\delta$ because the
ambient Haar measure is bi-invariant. On the quotient, conjugation followed
by right translation by $g$ sends the class of $x$ to that of $gx$.
Right invariance therefore identifies the orbital integrals.

`regularCartanLeviDescent` gives $\delta=t\exp Y$ with $t$ elliptic regular
in the Levi group. `regularCartanOrbitalMeasure` expresses the orbital integral
at $\delta$ as a positive finite scalar $c$ times the integral of
$|f((mnk)^{-1}\delta mnk)|$ over ${}^0L\times N\times K$.

Fix $m$ and put $z=m^{-1}\delta m=(m^{-1}tm)\exp Y$. In the averaged
constant term at $z$ the integrand $f(knzk^{-1})$ has compact support in
$N\times K$. Indeed $n=k^{-1}xkz^{-1}$ for $x$ in the support of $f$, so
$n$ ranges in a compact subset of the closed subgroup $N$. Fubini, the
inclusion of real numbers into the complex numbers and nonnegativity identify
the norm of the constant term with the nonnegative integral times the weight
$\exp(-\rho(H(z)))$.

Invert $n$, then substitute $n=zuz^{-1}u^{-1}$. The differential
$\operatorname{Ad}(z)-1$ on the nilradical is injective by regularity, so
`lintegral_nilradicalLangSubstitution_of_injective` applies. Now $n^{-1}z$
is $uzu^{-1}$. Inverting $u$ and $k$ gives the orbital integrand above.
Inversion preserves both Haar measures. The weight and the absolute
Jacobian are invariant under Levi conjugation, so their product $b$ is
independent of $m$ and is finite and positive. Tonelli and cancellation in
the extended nonnegative reals give the required multiplier $c/b$.
