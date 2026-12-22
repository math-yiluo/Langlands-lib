# Comparing the ordinary orbital integrals of the pair and shear

Use the lift-to-basis measure ratios of J. Arthur, *A stable trace
formula I. General expansions*, §1, pp. 18–19, (1.4), in the convention
of [OrbitalLift](../../OrbitalLift.md). Consider the height-domain points
of the [rational pair](Orbital.md) and the [centralizer shear](ModelOrbit.md).
The two quotient measures live on different spaces. `OrbitalRatios`
requires a measure on each quotient by the corresponding centralizer,
along with integrability and the individual ratio identities. These
conditions are analytic inputs.

Let $\gamma$ and $\alpha$ denote the respective orbital labels in the
invariant bases $D$ and $E$, and let $a,b\in\mathbb C^\times$ denote
the two ratios. The identities for the ordinary orbital integrals are
\[
 O_G(f)=aD_\gamma(f),\qquad O_H(t)=bE_\alpha(t).
\]
`ambient_value` and `descendant_value` specialize the two input identities.
Since the ratios are nonzero, `value_eq_iff` gives
\[
 O_G(f)=(a/b) O_H(t)\quad\Longleftrightarrow\quad D_\gamma(f)=E_\alpha(t).
\]
The scale is determined by the measures for fixed bases (`scale_eq`),
using uniqueness of each lift ratio. On a pair of tests with equal
nonzero basis evaluations, cancellation of $O_H(t)$ determines the same
scale uniquely (`scale_unique`). If the support of either test misses
its corresponding orbit, the support condition on that basis vector
forces the respective integral to vanish (`ambient_vanishes`,
`descendant_vanishes`). The equivalence does not establish that a given
pair of tests has equal basis evaluations.
