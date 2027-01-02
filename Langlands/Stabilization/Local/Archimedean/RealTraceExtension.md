# Finite-order tests in the trace expansion of real epsilon

`RealTraceExtensionStatement` is the extension argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, IX.8.7 (1), (3)–(4), printed pp. 1130–1132 (PDF pp. 570–572).
It applies on one regular torus chart. The input `U.Solution` gives the
smooth expansion (1), integrated against compactly supported auxiliary
tests $\varphi$. The geometric function is
$g_f(X)=I^{K\tilde M}(\exp(X)\eta,\omega,\epsilon^{K\tilde G}_{K\tilde M}(f))$,
written `T.value (D.epsilon h f.val)` in the chart, for the compact-finite
classes `K.classes`. The measure is `H.μ`, assumed additive Haar.
We require continuity of $g_f$ on the regular domain, a continuous positive
discriminant there, finite character support for each $f$ and integrability
on each spectral plane.

## Estimates and conclusion

`SupportFloor disc δ φ` means that $0<\delta\le 1$ and the discriminant
is at least $\delta$ on the closed support of $\varphi$. Capping at one
also covers the zero test. `U.JetEstimate` is (4) in difference form.
For a fixed order $m$ on the spectral side assume one order $a$ on the
test side works for all planes. For each plane $i$ and $j\le m$ there are
$c>0$ and $d\in\mathbb N$ such that
$$
 \|D^j u_i(\varphi)(x)-D^j u_i(\psi)(x)\|\le c\,\delta^{-d}R
$$
if $\delta$ works for both supports and the norms of all differences
$D^l\varphi-D^l\psi$ through order $a$ are everywhere at most $R$.
These are operator norms of real Fréchet derivatives. The common order
and the difference estimate on smooth tests are explicit hypotheses.

The conclusion gives an extension $v$ to $C_c^a$ tests, agreeing with $u$
on smooth ones. Its values are bounded $C^m$ functions on each plane and
satisfy the same kind of difference estimate. This gives continuity for
uniform convergence through order $a$ on tests supported in one compact
subset of the regular domain, since such a subset admits a common positive
lower bound. `H.FiniteExpansion` gives the affine symmetry and
$$
 \int \varphi(X)g_f(X)\,d\mu(X)
 =\sum_i\int v_i(\varphi)(x)\chi_{f,i}(x)\,d\mu_i(x).
$$
The pairing is bilinear with the inverse scalar convention for the symmetry
from `AffineSpectrum`. Values of $v$ outside the finite-order test space are
unconstrained. The two analytic inputs are `FiniteTestApproximationStatement`
and `TraceJetLimitStatement`.
