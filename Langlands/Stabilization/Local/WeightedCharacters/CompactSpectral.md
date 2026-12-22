# Compact Fourier coefficients and tempered weighted characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.2, pp. 1183 and 1186–1188, define coefficients of weighted characters on
vertical contours. The two lemmas at the ends of pp. 1186 and 1187 compare
the compact variant with ordinary invariant characters and with a continued
trace. `CompactSpectralStatement` makes the analytic steps explicit, using the
orbital classes and Levi maps of `CompactComparison`.

## Fourier comparison

Fix $\pi$, a height $X$ and a contour avoiding singularities. In
`contourCoefficient` the measure $\mu$ parametrizes the contour and
$e(t)=(\lambda+t)(X)$, with $t$ ranging over imaginary twists. The formula is

$$
 \mathcal F_{\mu,e}(F)=\int \exp(-e(t))F(t)\,d\mu(t).
$$

For periodic parameters one can use a section of the period quotient. The
formula uses the supplied measure and evaluation, so it also applies in the
archimedean case. The same phase occurs at each ambient Levi because the
inducing Levi and height stay fixed.

Use the local trace formula theory on one group for the initial weighted
character $K(t)_G(f)=J_{\tilde M}^{\tilde G}(\pi_{\lambda+t},f)$ and the
extension $J_G$ of its coefficient to almost compact tests. The hypotheses are
integrability of the weighted integrand for **every compact test** and the
identity $\mathcal F_{\mu,e}(K(\cdot)_G(f))=J_G(a_G f)$, where $a_G$ is the
inclusion. The invariant row $I$ satisfies the ordinary recursion for $J$.
The comparison maps $\theta$ satisfy X.4.2 (2) as in the local stabilization
theory of VIII–IX.

For every compact orbital class $q$, the weighted integrand for the compact
recursion is then integrable and

$$
 \mathcal F_{\mu,e}\big({}^c I_G(\pi,\lambda+\cdot,q)\big)
 = \sum_{L\le G} I_L\big(\theta_L^G(q)\big).
$$

The compact recursion uses `compactInvariant` on linear representatives.
Whenever the compact invariant character satisfies (1) on tests it agrees with
this construction by `eq_compactTheta` in `CompactComparisonProof`.

## Tempered trace on a line

Parametrize a complex line by $s\mapsto\lambda_0+s\eta$, with $\lambda_0,\eta$
imaginary. Thus real $s$ gives imaginary twists. Use any family $K$ meromorphic
on this line after evaluation on each test. For a tempered representation the
ordinary map is characterized at real $t$ by

$$
 K(t)_G=\tau_t\circ\phi_M^G a_G,
$$

where $\tau_t$ is the trace of the twist. This characterization is an explicit
input. It suffices to have a linear extension of the trace agreeing on the
images of these maps. The compact character on $q$ is meromorphic in $s$ and
agrees for real $t$ with $\tau_t(\theta_M^G(q))$. Any meromorphic continuation
of this last trace therefore agrees with the compact character as a germ on
every punctured neighborhood and in value at every common continuity point.
This gives the one-variable assertion on each such line. Existence of the
initial weighted character and its meromorphy belong to local trace formula
theory. The statement does not establish joint analyticity in several variables.
