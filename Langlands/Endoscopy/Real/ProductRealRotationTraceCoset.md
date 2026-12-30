# Densities on the determinant minus one component

`NegativeCoset m d` consists of the real orthogonal elements with determinant $-1$. For a bicontinuous rotation model $M$ with complex chart $E$, `negativeCoset` gives a homeomorphism from the norm-one slice onto this component. It is the map

$$
\delta(g)=M.\mathrm{inclusion}(g)\,E.\mathrm{realMirror}.
$$

The [mirror assembly](ProductRealRotationMirrorGroup.md) sends $(g,-1)$ to this point. The determinant recovers the second coordinate, and the inverse assembly followed by the first projection recovers $g$ since the norm-one slice is the whole group. These maps are continuous by the assembly homeomorphism and the full slice equivalence. On the compact Cartan, `negativeCoset_cartan` identifies the ordered torus coordinates realized by $\delta(g)$.

## Criterion for a proposed density

Take a Haar measure $\mu$ on the norm-one slice, connected real points, a compact Cartan with preconnected Cartan subgroup, a positive system, independent frame forms and orthogonal blocks. Assume matching discrete data, stability of the orthogonal section and an oriented spectrum. For proposed values $V$ on the negative coset with one entry per plane sign vector put

$$
v(g)=V(\delta(g)),\qquad b_X(g)=\mathrm{recoverTrace}(v(g),X).
$$

`existsUnique_cosetDensity_iff` tests for a unique family of full orthogonal extensions on the fixed representative spaces such that for all smooth tests $f$ and plane signs $r$ the [labelled full trace sum](ProductRealRotationTraceComparison.md) at $-1$ is the absolutely convergent integral of $f(g)v(g)_r$ against $\mu$. The criterion is the conjunction of three conditions.

* Almost everywhere, $v(g)$ is the alternating transform of $b(g)$ evaluated on all plane signs via the quotient and `supportComponent`.
* Each $b_X$ is locally integrable on the slice.
* The functions $f\mapsto\int f(g)b_X(g)\,d\mu(g)$ satisfy the [common test equations](ProductRealRotationTraceSlice.md) with the ordinary trace average for the mirror action.

The proof obtains a support bijection and some lifts from the discrete data. Transport uniqueness through `liftEquiv` on every class. The [density recovery theorem](ProductRealRotationTraceRecovery.md) separates the first condition and reduces the trace equations to individual traces. The first condition is independent of the chosen extensions. For the individual equations use `locallyIntegrable_iff_tests` and `existsUnique_traceIntegrals_iff`. The criterion makes no ellipticity assumption on the support of $V$.
