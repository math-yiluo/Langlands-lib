# Recovering the value at zero from Poisson summation

`phaseModulation` multiplies a function by $b(x,y)$ for the circle-valued bicharacter $b$ used in `phaseFourier`. This shifts the Fourier variable by $y$. The argument below supplies the zero-frequency counterpart to `integral_quadraticPhase_fourier` using only Poisson summation for these modulations.

Take a countable subgroup $\Gamma$ with a fundamental domain $s$ of mass one. Suppose that $b$ is trivial on $\Gamma\times\Gamma$ and that every nonzero $\gamma\in\Gamma$ gives a nontrivial character $b(\gamma,\cdot)$ on the ambient group. Then `integral_lattice_character` gives zero for its integral on $s$. Indeed translating $s$ preserves the integral of a periodic function by the fundamental domain theorem, while a suitable translation multiplies this integral by a scalar different from one.

`integral_phaseFourier_eq_zero_eval` assumes that $\widehat f$ is integrable, that $f$ is absolutely summable on $\Gamma$, that the lattice characters are measurable, and that Poisson summation holds for each modulation of $f$. Thus the periodization of $\widehat f$ at $y$ equals
$$\sum_{\gamma\in\Gamma} f(\gamma)b(\gamma,y).$$
Integrating over $s$ and using `integral_periodization` gives the integral of $\widehat f$ on the left. Absolute summability permits termwise integration on the right, where only $f(0)$ remains.
