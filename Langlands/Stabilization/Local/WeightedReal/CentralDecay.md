# Uniform spectral decay from individual polynomial bounds

`CentralDecayStatement` is a derived criterion for the individual summand
estimate on p. 471 of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, V.1.2. This is the estimate before the height cutoff
in the argument for (2) on p. 470.

Let $T$ be the smooth compact complex tests on a second-countable Hausdorff
smooth manifold, with the chart test topology. Consider continuous complex
linear forms $J_{\tau,v}$ on $T$, with $v$ in a finite-dimensional Euclidean
space $A$ and $\tau$ in any index set. For each test assume continuity in
$v$ and polynomial growth in $w=1+m(\tau)+\|v\|$, where $m$ is nonnegative.
Both the constant and the natural exponent in this growth bound may depend
on the test. They must be uniform in $\tau,v$.

Fix a split Cartan $H$ of a finite-dimensional complex Lie algebra. Use a
family of Harish-Chandra parameters $\Lambda_{\tau,v}$ with their central
characters $\chi_{\tau,v}$, in the mirror Verma convention. Assume
$w\le B(1+q(\Lambda_{\tau,v}))$ for one positive constant $B$ and a complex
seminorm $q$ on the Cartan dual. For every central enveloping algebra element
$z$ and every $f$ require a single test $g$ supported in the closed support of
$f$ with

$$
J_{\tau,v}(g)=\chi_{\tau,v}(z)J_{\tau,v}(f)
$$

simultaneously for all indices and frequencies. Central differentiation is the
intended source of $g$.

Then for every natural $N$ there is a continuous seminorm $\alpha_N$ on $T$
with

$$
|J_{\tau,v}(f)|(1+m(\tau))^N(1+\|v\|)^N\le\alpha_N(f).
$$

For each $\tau,f$ the spectral function is integrable for Euclidean volume.
A second continuous seminorm for each $N$ bounds both its integral of the
absolute value and the absolute value of its negative-exponent height Fourier
coefficient, each multiplied by $(1+m(\tau))^N$, uniformly also in the
height. Each fixed coefficient is continuous in $f$.

The criterion leaves verification of the initial growth and parameter data
for actual weighted characters to the application. It gives continuous
seminorms in the chart topology without identifying them with a specific
finite sum of invariant derivative bounds on a fixed support.
