# The two real elementwise weighted orbital integrals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.3, p. 474, uses the modification of Arthur's integral in II.1.5, pp. 194–196.
`arthurJ` and `weightedJ` write the limits of II.1.2(2), p. 186 and II.1.5(1),
p. 194 for any element of a real Levi chart. The test is a compact smooth
function in the ambient real group chart.

## Common quotient

Use the coordinates of `RealJData`. For \(p\in M(\mathbb R)\) let \(N_p\) be
the real points of the algebraic neutral centralizer (`neutral`), and set
\(H_p=j(N_p)\). `RealOrbitMeasures` transports the supplied Haar measure `dh`
by the topological group isomorphism induced by \(j\). Its `orbit` uses the
corresponding quotient measure for `dg` on \(H_p\backslash G(\mathbb R)\).

Write \(t=\exp X\) for the central perturbation in the Levi and
\(x_X=j(tp)z\) for the point in the ambient chart. The exponential coordinates
are a continuous injective additive-to-multiplicative map fixed by the twist,
with the specified projected logarithmic height. Centrality implies
\(y^{-1}tp\tau(y)=t(y^{-1}p\tau(y))\), so `perturbation_le` gives the same
subgroup of the stabilizer for every \(X\). This suffices to write all
integrals on the common quotient, as in the proof on p. 194.

`LargerLevi` supplies a compatible inclusion into a Levi with the same origin
and projected parabolic heights. All the compact subgroups agree. For each
\(L\) in `leviSpaces R a`, use Euclidean volume on `relativeSpace R L` for the
hull weight \(v_L\). For \(L=a\) use the starting heights. `weight_mul`
applies left invariance in the larger Levi to prove that \(v_L\) descends
through \(H_p\).

## Two successive limits

For a chamber product \(r_X\), `perturbationSum` is
\[
 \sum_{L\in\mathcal L(\tilde M)} r_{\tilde M}^{L}(X)
 D^{\tilde G}(x_X)^{1/2}
 \int_{H_p\backslash G(\mathbb R)}
 \omega(g) f(g^{-1}x_X\theta(g))v_L(g)\,d\nu(g).
\]
The density is zero if the character is nontrivial on \(H_p\).
`leviCorrection` evaluates the inner spectral limit at zero using the
subsystem of roots vanishing on \(L\). `arthurSum` uses `arthurFamily`,
and `mwSum` uses `mwFamily` from `RealCorrection`. Finally `regularApproach`
takes \(X\to 0\) in \(a\) with every nonzero restricted root nonzero on \(X\).
Thus the outer limit stays within a neighborhood of the identity in the real
split component. If there are no such roots this is the ordinary neighborhood
filter at zero.

These are formulas in supplied group, height, measure and root coordinates.
One must still realize these coordinates for the group in question, verify
the neutral centralizer equality in general position, and establish absolute
integrability and existence of both limits. Lean's `integral` and `limUnder`
are total operations. The definitions alone make no assertion about their
values in the absence of those analytic properties.
