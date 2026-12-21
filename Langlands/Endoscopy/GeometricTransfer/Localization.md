# Prescribed support in the nonarchimedean orbital quotients

For a finite set $S$ of parameters, `ClopenTests.supported S` is the subspace
of the dual of the orbital quotient whose pullback kills every test vanishing
on the fibers above $S$. It is zero for $S=\varnothing$. The two realizations
use the quotients of [source tests](../SimultaneousTransfer/Source.md) and
[auxiliary stable tests](../SimultaneousTransfer/Stable.md), with the indicated
convergence hypotheses and chosen Haar coordinates.

* `sourceTests` uses a continuous parameter constant on rational twisted
  conjugacy classes. The orbital forms retain the character, the neutral
  centralizer measures and the square root of the discriminant. `source_support`
  identifies the sum of local duals over $S$ with the condition
  `Distribution.supportedOn` on the original Schwartz–Bruhat tests.
* `stableTests` takes a `StableParameter` on the downstairs group. The parameter
  of a regular lift is unchanged by geometric conjugacy upstairs followed by
  rational conjugacy downstairs. `stable_support` identifies the sum of local
  stable duals with the analogous vanishing condition on tests transforming
  by the inverse central character. The support set upstairs is the full
  inverse image of the indicated fibers downstairs.

## The cutoff argument

`ClopenTests` records both a function realization on $X$ and regular orbital
indices, with parameters in a common space $T$. Cutting a test by the pullback
of a clopen indicator multiplies every orbital evaluation by the value of the
indicator at its parameter. This property comes from `OrbitCut.normalized` and
`StableParameter.orbital` in the two realizations. It gives a linear operator
`project` on the quotient by preservation of the joint kernel.

The argument needs compactness of the image in $T$ of the nonzero locus of
each test. On the source this follows by continuity. On the auxiliary group,
`projectedSupport` proves that the projection of the nonzero locus is compact.
Indeed the zero locus is open by local constancy. The central character law
and the description of the kernel of the projection make the nonzero locus
saturated. Since the projection is an open continuous surjection, the projected
nonzero locus is closed. The support bound downstairs then gives compactness.

Assume $T$ is Hausdorff and zero-dimensional. Let $W_c$ be
`Weighted.OrbitalGerm.vanishing` for the filter of regular indices with
parameter approaching $c$. The space `away S` is $\bigcap_{c\in S} W_c$.
If a test vanishes over $S$, each $c\in S$ admits a clopen neighborhood
missing the compact parameter image of its nonzero locus. Cutting there gives
zero, so the class belongs to `away S`. Conversely `mem_away_iff` uses a finite
union of clopen neighborhoods to cut a representative of an element of
`away S` around $S$. The cutoff has all regular evaluations zero. Subtracting
it gives a representative vanishing on the prescribed fibers (`lift_away`).
Consequently `supported_eq_annihilator` and `supported_eq_sum` give
$$
  \mathrm{supported}(S) = \left(\bigcap_{c\in S} W_c\right)^\perp
  = \sum_{c\in S} W_c^\perp.
$$
The last equality uses [iSup_geometricAt](../Weighted/OrbitalSupportProof.md).

This is the cutoff argument of C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1,
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
I.5.1(1) pp. 119–120 and I.5.4(1) pp. 129–130, extended to the auxiliary
spaces of I.5.6 pp. 131–132 with the test conventions of I.2.4 pp. 34–35.
The lemma works for any parameters satisfying the given conditions. To use
it for a semisimple class one must identify the indicated fibers with the
loci of elements having semisimple part in that class. The existence of such
parameters and finiteness of rational orbits in these fibers are separate
geometric questions.
