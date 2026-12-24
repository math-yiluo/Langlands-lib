# A uniform real strip from support and Plancherel bounds

In Arthur, *A stable trace formula III*, §4, pp. 44–45, Lemma 4.1, the
strip for a fixed test must work for all archimedean multipliers. Here
`uniform_strip` derives this uniformity for the trace, residual and
endoscopic slices of recursively lifted tests under explicit analytic and
transfer hypotheses.

## Analytic hypotheses

For an adelic test $x$, `actedTest` at component $i$ is the norm-one test
obtained by applying the archimedean operator to the fixed lift of $x_i$
through central projection. `PlancherelControl` uses a spectral measure
$\mu$ for this component and original test, concentrated up to null sets
on $\|\operatorname{Re} z\|\le r$. The intended application uses a measure
from the regular representation. The definition does not require the discrete
characters of $x$ to lie in this strip.

For each speed $d\ge0$ assume there are compact sets $K,L$ in the norm-one
group, with $K$ having nonempty interior. For every $n\ge0$ and invariant
smooth multiplier test $a$ of radius $1+nd$, require an operator satisfying
the Laplace scalar law at all radii. Its acted test $h$ must have support in
$K^{n+1}L$ and satisfy the bound
$$ \int |h(g)|^2\,dg \le \int |\widehat a(z)|^2\,d\mu(z) $$
with the right integrand integrable. The operator may depend on the
component, the multiplier and the radius index $n$.

## Proof

Choose $d=\|v\|$ and a smoothing test $a$ of radius one with nonzero
transform at the specified label. Apply the hypothesis to the translates
`orbitShift` of $a$. By their transform formula, the common factor in the
squared transforms is $|\widehat a|^2$. `EnergyBound.of_laplace` absorbs
it into a finite measure absolutely continuous with respect to $\mu$.
`integral_norm_rate` from `ShiftEnergy` now gives an exponential $L^1$
bound whose rate works for every label at this component. Taking a common
upper bound over the finitely many components gives `ShiftEstimate`.

Assume this control at every site and that proper transfer maps take
strips into strips. `supported_of_shifts` first gives a strip for the
original test simultaneously at all spectral radii. For any other test
related to it by `Lifted` at each radius, the three slice identities in
`RecursiveMultiplier` preserve the same zeros. The scalar function may
vary with the radius and the strip stays fixed. The construction of the
operators, the spectral estimate, and the requisite transfer and lifting
properties are separate inputs.
