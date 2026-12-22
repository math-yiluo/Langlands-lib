# Character limits for a compact picture of normalized induction

The comparison of two orders of induction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §6.4, Lemma 6.4.3(1), pp. 111–113, motivates the
following specialization argument. It is derived from the compact model of
normalized induction and finite sampling of the Hecke action.

For a [series of twists](CompactCharts.md) `Y`, let `p` be a family of
parameters along a filter, with proposed limiting parameter `o`.
`Series.TwistLimit` requires convergence of the values of the unramified
characters at each Levi element. `Series.smooth` bundles each normalized
induction as a smooth representation. Assuming admissibility at `o`,
`Series.characterLimit` proves convergence of the distribution characters
at every Schwartz–Bruhat test with a fixed Haar measure. `Series.admissible`
transports admissibility to the other parameters. For the mixed exponents,
`EntireTwists.twistLimit` gets the pointwise convergence from the analyticity
in a [rational presentation](MixedPoles.md) and convergence of the exponents.

## Proof

For a fixed test choose a compact open subgroup $J$ inside the compact
subgroup $K$ of the picture so that the test is bi-invariant under $J$.
The chart preserves $J$-fixed vectors by equivariance under $K$. Conjugate
the integrated action on these vectors into the limiting fiber. Its trace
is the distribution character by `Character.distribution_eq_fixedVectors`
and invariance of trace under conjugation.

By `Hecke.fixedLevelActionSamples_action` the integrated action on a fixed
vector is a finite sum of group actions with points and weights independent
of the parameter. To evaluate the translate by $x$ at $k\in K$, write
$kx=qj$ by Iwasawa decomposition. The value at $j\in K$ is fixed in the
chart. The parabolic transformation law then leaves just the twist at the
projection of $q$ as a varying scalar. Thus every algebraic linear functional
on the inducing space converges on the evaluated sections.

On the finite-dimensional space of $J$-fixed vectors, these evaluations
followed by linear functionals separate points by injectivity of compact
restriction. Functionals with convergent values on the given family form
a subspace of the dual. Its annihilator is zero, so finite-dimensional
duality gives the entire dual. Applying this argument to each basis vector
and taking the sum of diagonal entries proves trace convergence. No topology
on the space of inducing vectors is required.
