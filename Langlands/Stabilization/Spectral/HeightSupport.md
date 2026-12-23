# Support on infinitesimal characters trivial on the fixed height space

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, p. 1205, impose triviality on the fixed split directions
for the infinitesimal character before the frequency shift.
`HeightSupportStatement` derives this condition for the selections entering
the normalized main and proper terms.

Let $B$ be the normalized datum for an inducing datum with proper family
$R$. For each $x$ in the fixed height space $A$, take the derivative at
zero of `B.infiniteLift` in direction $x$. This tangent $T(x)$ at the
identity recovers the prescribed logarithms. For each rational character
$\chi$, the differential of its logarithmic norm evaluated on $T(x)$ is
`B.embed x χ`. The map $T$ is injective. The real generators
$z(x)=\iota(1\otimes T(x))$ belong to the centre of the complex enveloping
algebra.

Use `ProperInputs` and finite enumerations for the proper family and its
regular classes. Form `R.terms` at an arbitrary label. For any label $j$
with $\nu_j(z(x))\ne 0$ for at least one $x$, the main selection and each
proper selection at $j$ are empty. For every integrable adelic test the
coefficient for $j$ is then zero at every height. Consequently `atRadius`
on any label set and with any radius function is unchanged by retaining
only the labels with $\nu_j(z(x))=0$ for every $x$. This equality of sums
does not require an absolute convergence premise.

The geometric inputs are the smooth lift in `SmoothHeightLift` and the
logarithmic differentials in `AdelicNormOneTangentFlow`. The support
condition comes from differentiating the trivial actions along the lift,
using `Datum.action_lift` and the induced action in `InducedSlice`.
